import KahlerRigidity.ContactBisectional
import KahlerRigidity.ContactBianchi
import KahlerRigidity.ContactGradient

/-!
# The directional curvature inequality

A null holomorphic sectional curvature has a local minimum in every
normal extension. Together with the second Bianchi identity this gives
a quadratic lower bound for the radial complex Hessian of the curvature.
-/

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

theorem curvature_zero_first (D : LeviCivitaData g) (x : X) (v w z : TX x) :
    D.curvatureTensor x 0 v w z = 0 := by
  simpa using D.curvatureTensor_smul_first x 0 v v w z

theorem curvature_zero_second (D : LeviCivitaData g) (x : X) (v w z : TX x) :
    D.curvatureTensor x v 0 w z = 0 := by
  rw [D.curvatureTensor_swap_first, curvature_zero_first, neg_zero]

theorem null_cross (hb : K.NonnegativeBisectional) (x : X) {u : TX x}
    (hu : D.curvatureTensor x u (K.J x u) u (K.J x u) = 0) (v : TX x) :
    D.curvatureTensor x u (K.J x u) v (K.J x u) = 0 := by
  unfold LeviCivitaData.curvatureTensor
  rw [K.curvature_J, K.null_curvature_action x hb hu, map_zero, map_zero, zero_apply]

theorem ddR_nonneg [T2Space X] (hb : K.NonnegativeBisectional) (x : X) {u : TX x}
    (hu : D.curvatureTensor x u (K.J x u) u (K.J x u) = 0) (a : TX x) :
    0 ≤ ddR D x a a u (K.J x u) u (K.J x u) := by
  obtain ⟨V,hV,hv,hn⟩ := normal_field D x u
  obtain ⟨A,hA,ha,_⟩ := normal_field D x a
  obtain ⟨F,hF,eF⟩ := (K.bisec_reg hV hV).extend
  have hm : IsLocalMin F x := by
    filter_upwards [eF] with y hy
    rw [hy,eF.self_of_nhds]
    unfold bisec
    rw [hv,hu]
    exact hb y _ _
  have hess := D.hessian_nonneg_of_isLocalMin hF hm (A x)
  rw [D.hessian_eq_of_eventuallyEq eF, K.bisec_second hA hV hV hn] at hess
  simp only [hn, ha, hv, map_zero, dR_zero₁, curvature_zero_first,
    mul_zero, add_zero] at hess
  rw [D.curvatureTensor_pair_swap x (ddField D A A V x),
    K.null_cross hb x hu] at hess
  linarith only [hess]

theorem radial_ddR [T2Space X] (hb : K.NonnegativeBisectional) (x : X) {u w : TX x}
    (hu : D.curvatureTensor x u (K.J x u) u (K.J x u) = 0)
    (hw : g.inner x w w = 1) :
    2 * D.curvatureTensor x u (K.J x u) w (K.J x w) ^ 2 ≤
      ddR D x u u u (K.J x u) w (K.J x w) +
      ddR D x (K.J x u) (K.J x u) u (K.J x u) w (K.J x w) := by
  linarith only [K.contact_bianchi hb x u w hu hw, K.ddR_nonneg hb x hu w,
    K.ddR_nonneg hb x hu (K.J x w)]

/-- Along the contact line the rotations and changes of length of V
cancel the first derivatives of the curvature in the weighted trace. -/
theorem moving_trace {V W : TM} {x : X} (hV : SmoothField V x) (hW : SmoothField W x)
    (hn : ∀ a, D.connection W x a = 0)
    {s : ℝ}
    (h₁ : D.connection V x (V x) = (-s) • V x)
    (h₂ : D.connection V x (K.J x (V x)) = s • K.J x (V x))
    (h₃ : ddField D V V V x + ddField D (K.rotate V) (K.rotate V) V x = 0) :
    K.planeTrace (K.bisec V W) x (V x) +
        4 * s * mvfderiv (𝓡 n) (K.bisec V W) x (V x) +
        4 * s ^ 2 * K.bisec V W x =
      ddR D x (V x) (V x) (V x) (K.J x (V x)) (W x) (K.J x (W x)) +
      ddR D x (K.J x (V x)) (K.J x (V x)) (V x) (K.J x (V x)) (W x) (K.J x (W x)) +
      2 * D.curvatureTensor x (V x) (K.J x (V x))
        (ddField D V V W x + ddField D (K.rotate V) (K.rotate V) W x) (K.J x (W x)) := by
  have hd : dR D x (K.J x (V x)) (K.J x (V x)) (K.J x (V x)) (W x) (K.J x (W x)) = 0 := by
    linarith only [dR_skew_first D x (K.J x (V x)) (K.J x (V x)) (K.J x (V x)) (W x)
      (K.J x (W x))]
  have hz := congrArg (fun v : TX x =>
    D.curvatureTensor x v (K.J x (V x)) (W x) (K.J x (W x))) h₃
  simp only [D.curvatureTensor_add_first, curvature_zero_first] at hz
  have hr : D.curvatureTensor x (K.J x (V x)) (K.J x (K.J x (V x))) (W x) (K.J x (W x)) =
      D.curvatureTensor x (V x) (K.J x (V x)) (W x) (K.J x (W x)) := by
    rw [D.curvatureTensor_pair_swap, K.rotate_pair, D.curvatureTensor_pair_swap]
  have hJ := K.bisec_second (K.rotate_reg hV) hV hW hn
  change D.hessian (K.bisec V W) x (K.J x (V x)) (K.J x (V x)) = _ at hJ
  have he : K.rotate V x = K.J x (V x) := rfl
  simp only [he] at hJ
  unfold planeTrace
  rw [K.bisec_second hV hV hW hn, hJ, K.bisec_first hV hW]
  simp only [bisec, h₁, h₂, hn, map_smul, D.curvatureTensor_smul_first,
    D.curvatureTensor_smul_second, D.curvatureTensor_add_third, curvature_zero_third,
    dR_smul₁, hd, hr]
  linarith only [hz]

/-- Equality at one vector in a quadratic-form inequality gives
polarized equality against every vector. -/
theorem bisec_eigenvector {x : X} {u w : TX x} {q b : ℝ}
    (hle : ∀ v, q * D.curvatureTensor x u (K.J x u) v (K.J x v) ≤ b * g.inner x v v)
    (he : q * D.curvatureTensor x u (K.J x u) w (K.J x w) = b * g.inner x w w)
    (v : TX x) :
    q * D.curvatureTensor x u (K.J x u) v (K.J x w) = b * g.inner x v w := by
  let A := 2 * (q * D.curvatureTensor x u (K.J x u) v (K.J x w) - b * g.inner x v w)
  let B := b * g.inner x v v - q * D.curvatureTensor x u (K.J x u) v (K.J x v)
  have h (t : ℝ) : t * A ≤ B := by
    have ht := hle (t • w + v)
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      D.curvatureTensor_add_third, D.curvatureTensor_add_last, D.curvatureTensor_smul_third,
      D.curvatureTensor_smul_last, K.swap_J_last x u (K.J x u) w v, g.symm x w v] at ht
    unfold A B
    linarith only [ht, congrArg (fun z => t ^ 2 * z) he]
  have hA : A = 0 := by
    by_contra hn
    have ht := h ((B+1)/A)
    rw [div_mul_cancel₀ _ hn] at ht
    linarith only [ht]
  unfold A at hA
  linarith only [hA]

end KahlerRigidity.Liu.ParallelComplexStructure
