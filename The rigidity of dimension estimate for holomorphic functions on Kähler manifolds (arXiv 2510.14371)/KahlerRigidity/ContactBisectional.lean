import KahlerRigidity.ContactCovariant
import KahlerRigidity.HolomorphicPolarization

/-! # Hessian of a bisectional curvature evaluation -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter PoincareMT
open scoped Manifold ContDiff Topology Bundle
namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {n : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 n) y
local notation "IT" => ((𝓡 n).prod (𝓡 n))
local notation "TX" => TangentSpace (𝓡 n)

/-- Both arguments are unnormalized real vector fields. -/
def bisec (V W : TM) (x : X) : ℝ :=
  D.curvatureTensor x (V x) (K.J x (V x)) (W x) (K.J x (W x))

theorem bisec_reg {V W : TM} {x : X} (hV : SmoothField V x) (hW : SmoothField W x) :
    SmoothGerm n (K.bisec V W) x :=
  curvature_reg D hV (K.rotate_reg hV) hW (K.rotate_reg hW)

theorem bisec_first {V W : TM} {x : X} (hV : SmoothField V x) (hW : SmoothField W x)
    (a : TX x) :
    mvfderiv (𝓡 n) (K.bisec V W) x a =
      dR D x a (V x) (K.J x (V x)) (W x) (K.J x (W x)) +
      2 * D.curvatureTensor x (D.connection V x a) (K.J x (V x)) (W x) (K.J x (W x)) +
      2 * D.curvatureTensor x (V x) (K.J x (V x)) (D.connection W x a) (K.J x (W x)) := by
  have h := derivative_R D hV (K.rotate_reg hV) hW (K.rotate_reg hW) a
  unfold rotate at h
  rw [K.parallel _ x hV.self_of_nhds, K.parallel _ x hW.self_of_nhds,
    K.swap_J_first x (V x) (D.connection V x a), K.swap_J_last x _ _ (W x) (D.connection W x a)]
    at h
  unfold bisec
  linarith only [h]

omit [IsManifold (𝓡 n) ∞ X] in
private theorem derivative_sum₂ {x : X} {P Q H : X → ℝ}
    (hP : SmoothGerm n P x) (hQ : SmoothGerm n Q x) (hH : SmoothGerm n H x) (a : TX x) :
    mvfderiv (𝓡 n) (fun y => P y + 2 * Q y + 2 * H y) x a =
      mvfderiv (𝓡 n) P x a + 2 * mvfderiv (𝓡 n) Q x a + 2 * mvfderiv (𝓡 n) H x a := by
  have h₁ := (Filter.Eventually.self_of_nhds hP).mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun y => 2 * Q y) x :=
    mdifferentiableAt_const.mul ((Filter.Eventually.self_of_nhds hQ).mdifferentiableAt (by simp))
  have h₃ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun y => 2 * H y) x :=
    mdifferentiableAt_const.mul ((Filter.Eventually.self_of_nhds hH).mdifferentiableAt (by simp))
  have hu : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun y => P y + 2 * Q y) x := h₁.add h₂
  rw [mvfderiv_fun_add hu h₃, mvfderiv_fun_add h₁ h₂, add_apply, add_apply,
    mvfderiv_const_mul, mvfderiv_const_mul]

theorem curvature_sub_first (D : LeviCivitaData g) (x : X) (a b v w z : TX x) :
    D.curvatureTensor x (a - b) v w z =
      D.curvatureTensor x a v w z - D.curvatureTensor x b v w z := by
  rw [eq_sub_iff_add_eq, ← D.curvatureTensor_add_first, sub_add_cancel]

theorem curvature_sub_third (D : LeviCivitaData g) (x : X) (u v a b z : TX x) :
    D.curvatureTensor x u v (a - b) z =
      D.curvatureTensor x u v a z - D.curvatureTensor x u v b z := by
  rw [eq_sub_iff_add_eq, ← D.curvatureTensor_add_third, sub_add_cancel]

theorem curvature_zero_last (D : LeviCivitaData g) (x : X) (u v z : TX x) :
    D.curvatureTensor x u v z 0 = 0 := by
  simpa using D.curvatureTensor_smul_last x 0 u v z z

theorem curvature_zero_third (D : LeviCivitaData g) (x : X) (u v z : TX x) :
    D.curvatureTensor x u v 0 z = 0 := by
  rw [D.curvatureTensor_swap_last, curvature_zero_last, neg_zero]

/-- Only the second field is normal at the point. The first one may
rotate within the complex line and change length. -/
theorem bisec_second {A V W : TM} {x : X} (hA : SmoothField A x)
    (hV : SmoothField V x) (hW : SmoothField W x) (hn : ∀ a, D.connection W x a = 0) :
    let C := D.connection V x (A x)
    D.hessian (K.bisec V W) x (A x) (A x) =
      ddR D x (A x) (A x) (V x) (K.J x (V x)) (W x) (K.J x (W x)) +
      4 * dR D x (A x) C (K.J x (V x)) (W x) (K.J x (W x)) +
      2 * D.curvatureTensor x (ddField D A A V x) (K.J x (V x)) (W x) (K.J x (W x)) +
      2 * D.curvatureTensor x C (K.J x C) (W x) (K.J x (W x)) +
      2 * D.curvatureTensor x (V x) (K.J x (V x)) (ddField D A A W x) (K.J x (W x)) := by
  let C := D.covariantDerivativeOnFields A V
  let H := D.covariantDerivativeOnFields A W
  have hc : SmoothField C x := connection_reg D hA hV
  have hh : SmoothField H x := connection_reg D hA hW
  have hr := curvature_deriv_reg D hA hV (K.rotate_reg hV) hW (K.rotate_reg hW)
  have h₁ := curvature_reg D hc (K.rotate_reg hV) hW (K.rotate_reg hW)
  have h₂ := curvature_reg D hV (K.rotate_reg hV) hh (K.rotate_reg hW)
  have he : (fun y => mvfderiv (𝓡 n) (K.bisec V W) y (A y)) =ᶠ[𝓝 x]
      fun y => dR D y (A y) (V y) (K.rotate V y) (W y) (K.rotate W y) +
        2 * D.curvatureTensor y (C y) (K.rotate V y) (W y) (K.rotate W y) +
        2 * D.curvatureTensor y (V y) (K.rotate V y) (H y) (K.rotate W y) := by
    filter_upwards [hV.eventually_nhds,hW.eventually_nhds] with y hv hw
    exact K.bisec_first hv hw _
  dsimp only
  rw [hessian_direction D hA (K.bisec_reg hV hW),
    Poincare.mvfderiv_eq_of_eventuallyEq he, derivative_sum₂ hr h₁ h₂,
    derivative_dR D hA hV (K.rotate_reg hV) hW (K.rotate_reg hW),
    derivative_R D hc (K.rotate_reg hV) hW (K.rotate_reg hW),
    derivative_R D hV (K.rotate_reg hV) hh (K.rotate_reg hW), K.bisec_first hV hW]
  unfold C H rotate ddField LeviCivitaData.covariantDerivativeOnFields
  simp only [
    K.parallel _ x hV.self_of_nhds, K.parallel _ x hW.self_of_nhds, hn, map_zero,
    dR_zero₃, dR_zero₄, curvature_zero_third, curvature_zero_last,
    curvature_sub_first, zero_add, add_zero, sub_zero]
  rw [K.dR_swap_J_first x (A x) (V x) (D.connection V x (A x))]
  ring

end KahlerRigidity.Liu.ParallelComplexStructure
