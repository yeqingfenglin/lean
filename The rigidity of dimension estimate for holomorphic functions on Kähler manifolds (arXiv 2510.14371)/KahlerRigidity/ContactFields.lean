import KahlerRigidity.ContactMaximum
import KahlerRigidity.LiuRicci
import PoincareLib.Geometry.Riemannian.Curvature.LocalSecondBianchi

/-!
# Field calculations on a complex line

We keep both the Hessian of a scalar test and the second covariant
derivative of its vector arguments. This makes the connection corrections
in a moving frame explicit.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle
namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {n : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 n) y
local notation "IT" => ((𝓡 n).prod (𝓡 n))
local notation "TX" => TangentSpace (𝓡 n)

abbrev SmoothField (V : TM) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 n) IT ∞ (T% V) y

def rotate (V : TM) : TM := fun y => K.J y (V y)

theorem rotate_reg {V : TM} {x : X} (hV : SmoothField V x) :
    SmoothField (K.rotate V) x := by
  filter_upwards [hV] with y hy
  exact K.smooth V y hy

theorem gradient_reg (D : LeviCivitaData g) {F : X → ℝ} {x : X}
    (hF : SmoothGerm n F x) : SmoothField (D.gradient F) x := by
  filter_upwards [hF] with y hy
  exact D.contMDiffAt_gradient hy

theorem connection_reg (D : LeviCivitaData g) {V W : TM} {x : X}
    (hV : SmoothField V x) (hW : SmoothField W x) :
    SmoothField (D.covariantDerivativeOnFields V W) x := by
  filter_upwards [hV,hW] with y hv hw
  exact D.contMDiffAt_covariantDerivativeOnFields hv hw

theorem inner_reg (g : RiemannianMetric n X) {V W : TM} {x : X}
    (hV : SmoothField V x) (hW : SmoothField W x) :
    SmoothGerm n (fun y => g.inner y (V y) (W y)) x := by
  filter_upwards [hV,hW] with y hv hw
  have h := ((g.contMDiff y).clm_bundle_apply hv).clm_bundle_apply hw
  simpa using (Bundle.contMDiffAt_totalSpace.mp h).2

theorem inner_derivative (D : LeviCivitaData g) {V W : TM} {x : X}
    (hV : SmoothField V x) (hW : SmoothField W x) (a : TX x) :
    mvfderiv (𝓡 n) (fun y => g.inner y (V y) (W y)) x a =
      g.inner x (D.connection V x a) (W x) +
      g.inner x (V x) (D.connection W x a) := by
  have h := D.mvfderiv_inner (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) a)
    (hV.self_of_nhds.mdifferentiableAt (by simp))
    (hW.self_of_nhds.mdifferentiableAt (by simp))
  simpa only [LeviCivitaData.covariantDerivativeOnFields, FiberBundle.extend_apply_self] using h

def ddField (D : LeviCivitaData g) (A B V : TM) (x : X) : TX x :=
  D.connection (D.covariantDerivativeOnFields B V) x (A x) -
    D.connection V x (D.connection B x (A x))

theorem ddField_comm (D : LeviCivitaData g) {A B V : TM} {x : X}
    (hA : SmoothField A x) (hB : SmoothField B x) (hV : SmoothField V x) :
    ddField D A B V x - ddField D B A V x = D.curvature x (A x) (B x) (V x) := by
  obtain ⟨s,hs,ho,hx⟩ := mem_nhds_iff.mp (hA.and (hB.and hV))
  have h₁ : VecSmooth s A := fun y hy =>
    (show ContMDiffAt (𝓡 n) IT ∞ (T% A) y from (hs hy).1).contMDiffWithinAt
  have h₂ : VecSmooth s B := fun y hy =>
    (show ContMDiffAt (𝓡 n) IT ∞ (T% B) y from (hs hy).2.1).contMDiffWithinAt
  have h₃ : VecSmooth s V := fun y hy =>
    (show ContMDiffAt (𝓡 n) IT ∞ (T% V) y from (hs hy).2.2).contMDiffWithinAt
  rw [← D.curvatureOnFields_eq_curvature ho A B V h₁ h₂ h₃ hx,
    LeviCivitaData.curvatureOnFields, ← D.covariantDerivativeOnFields_sub_swap
      (hA.self_of_nhds.mdifferentiableAt (by simp))
      (hB.self_of_nhds.mdifferentiableAt (by simp)), map_sub]
  unfold ddField LeviCivitaData.covariantDerivativeOnFields
  abel

theorem hessian_direction (D : LeviCivitaData g) {A : TM} {F : X → ℝ} {x : X}
    (hA : SmoothField A x) (hF : SmoothGerm n F x) :
    D.hessian F x (A x) (A x) =
      mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) F y (A y)) x (A x) -
      mvfderiv (𝓡 n) F x (D.connection A x (A x)) :=
  (D.hessian_eq_inner_connection_gradient (Filter.Eventually.self_of_nhds hF) _ _).trans
    (D.hessianOnFields_eq_inner_connection_gradient
      (Filter.Eventually.self_of_nhds hF) A (hA.self_of_nhds.mdifferentiableAt (by simp))).symm

theorem hessian_field_sq (D : LeviCivitaData g) {A V : TM} {x : X}
    (hA : SmoothField A x) (hV : SmoothField V x) :
    D.hessian (fun y => g.inner y (V y) (V y)) x (A x) (A x) =
      2 * g.inner x (ddField D A A V x) (V x) +
      2 * g.inner x (D.connection V x (A x)) (D.connection V x (A x)) := by
  have hW := connection_reg D hA hV
  have he : (fun y => mvfderiv (𝓡 n) (fun z => g.inner z (V z) (V z)) y (A y))
      =ᶠ[𝓝 x] fun y => 2 * g.inner y (D.covariantDerivativeOnFields A V y) (V y) := by
    filter_upwards [hV.eventually_nhds] with y hy
    rw [inner_derivative D hy hy, g.symm y (V y), two_mul]
    rfl
  rw [hessian_direction D hA (inner_reg g hV hV),
    Poincare.mvfderiv_eq_of_eventuallyEq he, mvfderiv_const_mul,
    inner_derivative D hW hV, inner_derivative D hV hV, g.symm x (V x)]
  simp only [ddField, LeviCivitaData.covariantDerivativeOnFields, map_sub, sub_apply]
  ring

variable [T2Space X]

/-- A vanishing trace on every complex line polarizes to the
antilinearity of the covariant derivative of the gradient. -/
theorem gradient_anti {F : X → ℝ} {x : X}
    (hr : SmoothGerm n F x) (ht : ∀ a, K.planeTrace F x a = 0)
    (a : TX x) :
    K.J x (D.connection (D.gradient F) x (K.J x a)) =
      D.connection (D.gradient F) x a := by
  obtain ⟨G,hG,he⟩ := hr.extend
  have hs (v w : TX x) :
      g.inner x (D.connection (D.gradient F) x v) w =
      g.inner x (D.connection (D.gradient F) x w) v := by
    rw [← D.hessian_eq_inner_connection_gradient (Filter.Eventually.self_of_nhds hr),
      ← D.hessian_eq_inner_connection_gradient (Filter.Eventually.self_of_nhds hr),
      ← D.hessian_eq_of_eventuallyEq he, ← D.hessian_eq_of_eventuallyEq he,
      D.hessian_symm hG]
  apply (g.inner_isInvertible _).injective
  ext b
  rw [K.skew]
  have h₁ := ht a
  have h₂ := ht b
  have h₃ := ht (a+b)
  simp only [planeTrace, D.hessian_eq_inner_connection_gradient
    (Filter.Eventually.self_of_nhds hr), map_add, add_apply] at h₁ h₂ h₃
  linarith only [h₁, h₂, h₃, hs a b, hs (K.J x a) (K.J x b)]

omit [T2Space X] in
theorem ddField_anti {A B V : TM} {x : X}
    (hB : SmoothField B x) (hV : SmoothField V x)
    (h : ∀ᶠ y in 𝓝 x, ∀ a, K.J y (D.connection V y (K.J y a)) = D.connection V y a) :
    K.J x (ddField D A (K.rotate B) V x) = ddField D A B V x := by
  let W := D.covariantDerivativeOnFields (fun y => K.J y (B y)) V
  have hW := connection_reg D (K.rotate_reg hB) hV
  have hBV := connection_reg D hB hV
  have he : D.connection (fun y => K.J y (W y)) x =
      D.connection (D.covariantDerivativeOnFields B V) x := by
    obtain ⟨s,hs,ho,hx⟩ := mem_nhds_iff.mp h
    apply D.connection.isCovariantDerivativeOn.congr_of_eqOn
      ((K.smooth W x hW.self_of_nhds).mdifferentiableAt (by simp))
      (hBV.self_of_nhds.mdifferentiableAt (by simp)) (ho.mem_nhds hx)
    exact fun y hy => hs hy (B y)
  unfold ddField rotate
  rw [map_sub, K.parallel B x hB.self_of_nhds, h.self_of_nhds,
    ← K.parallel W x hW.self_of_nhds, he]

omit [T2Space X] in
theorem ddField_anti_trace {A V : TM} {x : X}
    (hA : SmoothField A x) (hV : SmoothField V x)
    (h : ∀ᶠ y in 𝓝 x, ∀ a, K.J y (D.connection V y (K.J y a)) = D.connection V y a) :
    ddField D A A V x + ddField D (K.rotate A) (K.rotate A) V x =
      K.J x (D.curvature x (A x) (K.J x (A x)) (V x)) := by
  have h₁ := ddField_comm D hA (K.rotate_reg hA) hV
  have h₂ := K.ddField_anti (A := A) hA hV h
  have h₃ := K.ddField_anti (A := K.rotate A) hA hV h
  change _ = K.J x (D.curvature x (A x) (K.rotate A x) (V x))
  rw [← h₁, map_sub, h₂, ← h₃, K.sq, sub_neg_eq_add]

end KahlerRigidity.Liu.ParallelComplexStructure
