import PDEWeak.SeedKernel

/-!
# Mollification with quantitative derivative bounds

We rescale the input and use a single probability kernel. The estimates
use the derivative bounds in PDEWeak.SeedKernel, choosing constants
before quantifying over the bounded inputs and allowing any real dilation.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
open KEBall KEBall.BedfordTaylor PshLines
open PshLines.FirstPass (ComplexModel)
open PshLines.Regularization.HolomorphicPullback
noncomputable section
namespace PDEWeak.LLZ

variable {n : ℕ}
local notation "X" => ComplexModel n

def kernel (n : ℕ) : ComplexModel n → ℝ := explicitRadialKernel 1 one_pos 0

def smoothLog (q : ℝ) (V : X → ℝ) (z : X) : ℝ :=
  translationPairing volume (fun y => V (q⁻¹ • y)) (kernel n) (q • z)

/-- Scalar order is preserved on the closed averaging ball. -/
theorem smoothLog_interval {q a b : ℝ} (hq : 0 < q) {V : X → ℝ} (hv : Continuous V)
    {z : X} (h : ∀ y ∈ closedBall z q⁻¹, a ≤ V y ∧ V y ≤ b) :
    a ≤ smoothLog q V z ∧ smoothLog q V z ≤ b := by
  let f (x : X) := V (q⁻¹ • x)
  let k := kernel n
  have hf : Continuous f := by unfold f; fun_prop
  have hk : Integrable k volume := integrable_of_integral_eq_one (explicitRadialKernel_integral_one 1 one_pos 0)
  have hi := integrable_translationPairing (μ := volume) hf.locallyIntegrable
    (explicitRadialKernel_hasCompactSupport 1 one_pos 0)
    (explicitRadialKernel_contDiff 1 one_pos 0).continuous (q • z)
  have hc (c : ℝ) : ∫ x, c * k (x-q • z) = c := by
    rw [integral_const_mul,integral_sub_right_eq_self]
    exact (congrArg (c * ·) (explicitRadialKernel_integral_one (n := n) 1 one_pos 0)).trans
      (mul_one c)
  have hs (x : X) : a * k (x-q • z) ≤ f x * k (x-q • z) ∧
      f x * k (x-q • z) ≤ b * k (x-q • z) := by
    by_cases hx : k (x-q • z) = 0
    · simp [hx]
    have ht : x-q • z ∈ tsupport k := subset_tsupport k hx
    have he : tsupport k = closedBall 0 1 := by
      simp [k,kernel,explicitRadialKernel_tsupport]
    rw [he] at ht
    have hm : q⁻¹ • x ∈ closedBall z q⁻¹ := by
      rw [mem_closedBall,dist_eq_norm,
        show q⁻¹ • x - z = q⁻¹ • (x-q • z) by rw [smul_sub,inv_smul_smul₀ hq.ne'],
        norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (mem_closedBall_zero_iff.mp ht)
    have hp : 0 ≤ k (x-q • z) := explicitRadialKernel_nonneg 1 one_pos 0 _
    exact ⟨mul_le_mul_of_nonneg_right (h _ hm).1 hp, mul_le_mul_of_nonneg_right (h _ hm).2 hp⟩
  exact ⟨(hc a).symm.le.trans (integral_mono ((hk.comp_sub_right _).const_mul a) hi
      (fun x => (hs x).1)),
    (integral_mono hi ((hk.comp_sub_right _).const_mul b) (fun x => (hs x).2)).trans_eq (hc b)⟩

/-- At dilation 16T and input size MT, the derivative bounds grow
quadratically and cubically in T, respectively. -/
theorem smoothLog_bounds (n : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ A : ℝ, 0 < A ∧ ∀ T : ℝ, 1 ≤ T → ∀ V : ComplexModel n → ℝ,
      Continuous V → (∀ x, ‖V x‖ ≤ M*T) →
      let p := smoothLog (16*T) V ∘ complexCoordinates n
      ContDiff ℝ ∞ p ∧ (∀ x, ‖fderiv ℝ p x‖ ≤ A*T^2) ∧
        (∀ x, ‖KEBall.realHessian p x‖ ≤ A*T^3) := by
  let k := kernel n
  have hk : ContDiff ℝ ∞ k := explicitRadialKernel_contDiff 1 one_pos 0
  have hs : HasCompactSupport k := explicitRadialKernel_hasCompactSupport 1 one_pos 0
  let B := M * ∫ y, ‖fderiv ℝ k y‖
  let C := M * ∫ y, ‖fderiv ℝ (fderiv ℝ k) y‖
  let A := max 1 (max (16*B) (256*C))
  have hA : 0 < A := one_pos.trans_le (le_max_left _ _)
  have hB : 16*B ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC : 256*C ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨A,hA,?_⟩
  intro T hT V hv hb p
  have ht : 0 < T := one_pos.trans_le hT
  let q := 16*T
  have hq : 0 < q := by unfold q; positivity
  let g (x : ComplexModel n) := V (q⁻¹ • x)
  have hg : Continuous g := by unfold g; fun_prop
  have hgm (x : ComplexModel n) : ‖g x‖ ≤ M*T := hb _
  let P := translationPairing volume g k
  have hP : ContDiff ℝ ∞ P := contDiff_translationPairing hg.locallyIntegrable hs hk
  let D : E n →L[ℝ] ComplexModel n :=
    q • (complexCoordinates n).toContinuousLinearEquiv.toContinuousLinearMap
  have hD (v : E n) : ‖D v‖ = q * ‖v‖ := by
    change ‖q • complexCoordinates n v‖ = _
    rw [norm_smul,Real.norm_of_nonneg hq.le,LinearIsometryEquiv.norm_map]
  have he : p = P ∘ D := rfl
  rw [he]
  refine ⟨hP.comp D.contDiff,?_,?_⟩
  · intro x
    rw [((hP.differentiable (by simp) (D x)).hasFDerivAt.comp x D.hasFDerivAt).fderiv]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv'
    rw [ContinuousLinearMap.comp_apply]
    refine (Seed.gradient_bound hg.locallyIntegrable (mul_pos hM ht) hgm hk hs (D x) (D v)).trans ?_
    rw [hD,hv',mul_one]
    apply le_trans _ (mul_le_mul_of_nonneg_right hB (sq_nonneg T))
    unfold B q
    exact le_of_eq (by ring)
  intro x
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv'
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro w hw
  have hess : KEBall.realHessian (P ∘ D) x v w =
      PshLines.realHessian P (D x) (D v) (D w) := by
    simpa only [zero_add,PshLines.realHessian_eq_fderiv,KEBall.realHessian,Function.comp_def]
      using PshLines.realHessian_comp_affine
        (hP.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) D 0 x v w
  rw [hess]
  refine (Seed.second_derivative_bound hg.locallyIntegrable (mul_pos hM ht) hgm hk hs
    (D x) (D v) (D w)).trans ?_
  rw [hD,hD,hv',hw,mul_one]
  apply le_trans _ (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ T^3))
  unfold C q
  exact le_of_eq (by ring)

end PDEWeak.LLZ
