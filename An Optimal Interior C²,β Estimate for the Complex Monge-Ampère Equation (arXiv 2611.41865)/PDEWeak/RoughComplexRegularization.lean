import PDEWeak.RoughMatrix
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Mollification and uniqueness of the weak complex Hessian

Testing each entry against a translated kernel identifies the complex
Hessian of the regularization. Positivity and unit mass of this kernel
preserve the essential bound in the entrywise matrix norm.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Filter Metric Set MeasureTheory PshLines InteriorCMA
open scoped ContDiff ENNReal Matrix.Norms.Elementwise
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
noncomputable section
namespace PDEWeak.Rough
variable {n : ℕ} {o z : ComplexModel n} {u : ComplexModel n → ℝ}
  {r R : ℝ} {U V : ComplexModel n → Herm n}
local notation "X" => ComplexModel n

private theorem entry_integrable (hU : IntegrableOn U (ball o R) volume) (i k : Fin n) :
    IntegrableOn (fun y => U y i k) (ball o R) volume := by
  have hc : Continuous (fun A : Herm n => A i k) := continuous_id.matrix_elem i k
  exact hU.norm.mono' (hc.comp_aestronglyMeasurable hU.1)
    (Eventually.of_forall fun y => Matrix.norm_entry_le_entrywise_sup_norm (U y))

private theorem tested_entry_integrable (hU : IntegrableOn U (ball o R) volume) (i k : Fin n)
    {ψ : X → ℝ} (hψ : ContDiff ℝ ∞ ψ) (ht : tsupport ψ ⊆ ball o R) :
    Integrable (fun y => ψ y • U y i k) volume := by
  apply ((entry_integrable hU i k).continuousOn_smul_of_subset hψ.continuous.continuousOn
    (isCompact_closedBall _ _) measurableSet_ball
    ball_subset_closedBall).integrable_of_forall_notMem_eq_zero
  intro y hy
  rw [image_eq_zero_of_notMem_tsupport (mt (@ht y) hy), zero_smul]

private theorem WeakComplexHessian.tested_entry (h : WeakComplexHessian o R u U)
    (hU : IntegrableOn U (ball o R) volume) (i k : Fin n)
    {ψ : X → ℝ} (hψ : ContDiff ℝ ∞ ψ) (ht : tsupport ψ ⊆ ball o R) :
    (∫ y, ψ y • U y i k) =
      ((∫ y, u y * (complexHessian ψ y i k).re : ℝ) : ℂ) +
      (∫ y, u y * (complexHessian ψ y i k).im : ℝ) * Complex.I := by
  obtain ⟨hr,hi⟩ := h i k ψ hψ ht
  rw [← hr, ← hi, ← integral_re_add_im (tested_entry_integrable hU i k hψ ht)]
  simp only [RCLike.re_to_complex, RCLike.im_to_complex,
    RCLike.I_to_complex, Complex.smul_re, Complex.smul_im, smul_eq_mul, mul_comm (ψ _)]
  rfl

private theorem component_approx (hu : Continuous u) (j : ℕ) (z a b c d : X) (s : ℝ) :
    component a b c d s (approx u j) z =
      ∫ y, u y * component a b c d s (kernel j z) y := by
  have he (v w : X) : realHessian (approx u j) z v w =
      ∫ y, u y * realHessian (kernel j z) y v w := by
    unfold approx mollify
    rw [realHessian_translationPairing hu.locallyIntegrable
      (bump n j).hasCompactSupport_normed (bump n j).contDiff_normed]
    apply integral_congr_ae
    filter_upwards with y
    exact congrArg (u y * ·) (realHessian_comp_sub _ z y v w).symm
  have hi (v w : X) : Integrable (fun y => u y * realHessian (kernel j z) y v w) volume := by
    have hc := continuous_realHessian (contDiff_infty.mp (kernel_contDiff j z) 2) v w
    have ht : HasCompactSupport (fun y => realHessian (kernel j z) y v w) :=
      (kernel_compact j z).of_isClosed_subset isClosed_closure (tsupport_realHessian_subset _ v w)
    exact (hu.mul hc).integrable_of_hasCompactSupport ht.mul_left
  simp only [component, he, ← mul_div_assoc, mul_add, mul_left_comm _ s]
  rw [integral_div, integral_add (hi a b) ((hi c d).const_mul s), integral_const_mul]

/-- On every translate supported in the test domain, mollification commutes
with taking the complex Hessian, entry by entry. -/
theorem WeakComplexHessian.approx_entry (h : WeakComplexHessian o R u U)
    (hu : Continuous u) (hU : IntegrableOn U (ball o R) volume)
    {j : ℕ} (hs : tsupport (kernel j z) ⊆ ball o R) (i k : Fin n) :
    complexHessian (approx u j) z i k = ∫ y, kernel j z y • U y i k := by
  rw [h.tested_entry hU i k (kernel_contDiff j z) hs]
  conv_lhs => rw [← Complex.re_add_im (complexHessian (approx u j) z i k)]
  simp only [real_entry, imag_entry, component_approx hu]

/-- The essential bound of the weak complex Hessian controls every smooth
regularization on a smaller closed ball. -/
theorem WeakComplexHessian.approx_bounded (h : WeakComplexHessian o R u U)
    (hu : Continuous u) (hU : MemLp U ⊤ (volume.restrict (ball o R)))
    (hi : r + 1/32 < R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j, ∀ z ∈ closedBall o r, ‖complexHessian (approx u j) z‖ ≤ B := by
  let _ : IsFiniteMeasure (volume.restrict (ball o R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let B := lpNorm U ⊤ (volume.restrict (ball o R))
  have hB : 0 ≤ B := lpNorm_nonneg
  have hb : ∀ᵐ y ∂volume, y ∈ ball o R → ‖U y‖ ≤ B :=
    (ae_restrict_iff' measurableSet_ball).mp (ae_le_lpNorm_exponent_top hU)
  refine ⟨B, hB, fun j z hz => (Matrix.norm_le_iff hB).mpr fun i k => ?_⟩
  have hs : tsupport (kernel j z) ⊆ ball o R :=
    bump_support (by linarith : R - 1/32 + 1/32 ≤ R)
      (closedBall_subset_ball (by linarith : r < R - 1/32) hz) j
  rw [h.approx_entry hu (hU.integrable le_top) hs i k]
  have hk : Integrable (kernel j z) volume :=
    (kernel_contDiff j z).continuous.integrable_of_hasCompactSupport (kernel_compact j z)
  refine (norm_integral_le_of_norm_le (hk.mul_const B) ?_).trans ?_
  · filter_upwards [hb] with y hy
    have hn : 0 ≤ kernel j z y := (bump n j).nonneg_normed _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hn]
    by_cases hy' : y ∈ ball o R
    · exact mul_le_mul_of_nonneg_left
        ((Matrix.norm_entry_le_entrywise_sup_norm (U y)).trans (hy hy')) hn
    rw [image_eq_zero_of_notMem_tsupport (mt (@hs y) hy'), zero_mul, zero_mul]
  · rw [integral_mul_const]
    unfold kernel
    rw [integral_sub_right_eq_self, (bump n j).integral_normed, one_mul]

/-- Two square-integrable representatives of the same distributional
complex Hessian agree almost everywhere throughout the test ball. -/
theorem WeakComplexHessian.unique (hU : WeakComplexHessian o r u U)
    (hV : WeakComplexHessian o r u V)
    (hi : MemLp U 2 (volume.restrict (ball o r)))
    (hj : MemLp V 2 (volume.restrict (ball o r))) :
    U =ᵐ[volume.restrict (ball o r)] V := by
  let _ : IsFiniteMeasure (volume.restrict (ball o r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hu : IntegrableOn U (ball o r) volume := hi.integrable (by norm_num)
  have hv : IntegrableOn V (ball o r) volume := hj.integrable (by norm_num)
  have he (i k : Fin n) : ∀ᵐ y ∂volume.restrict (ball o r), U y i k = V y i k := by
    have hh : ∀ᵐ y ∂volume, y ∈ ball o r →
        ((fun x => U x i k) - (fun x => V x i k)) y = 0 := by
      apply isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((entry_integrable hu i k).sub (entry_integrable hv i k)).locallyIntegrableOn
      intro ψ hψ _ ht
      simp only [Pi.sub_apply, smul_sub]
      rw [integral_sub (tested_entry_integrable hu i k hψ ht)
          (tested_entry_integrable hv i k hψ ht), hU.tested_entry hu i k hψ ht,
        hV.tested_entry hv i k hψ ht, sub_self]
    filter_upwards [ae_restrict_of_ae hh, ae_restrict_mem measurableSet_ball] with y hy hy'
    exact sub_eq_zero.mp (hy hy')
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (he i))] with y hy
  exact Matrix.ext hy

end PDEWeak.Rough
