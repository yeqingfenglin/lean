import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A differential criterion from inverse oscillation

At a critical point, restriction to a kernel direction has quadratic
growth. Inverse oscillation bounded on balls shrinking by a factor
of 4096 at each step, with amplitudes shrinking by a factor of 128,
excludes such directions.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter Metric
open scoped Topology ContDiff ComplexConjugate

namespace KahlerRigidity.RealInverse


variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {a : V} {F : V → W}

private theorem quadratic_error (hf : ContDiffAt ℝ ∞ F a) :
    ∃ B : ℝ, ∀ᶠ x in 𝓝 a, ‖F x - F a - fderiv ℝ F a (x-a)‖ ≤ B*‖x-a‖^2 := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ F) a := (hf.fderiv_right (m:=∞) le_rfl).of_le (by simp)
  obtain ⟨B,U,hU,hB⟩ := hfd.exists_lipschitzOnWith
  have hs : ∀ᶠ x in 𝓝 a, x ∈ U ∧ DifferentiableAt ℝ F x :=
    (eventually_mem_set.mpr hU).and
      (((hf.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)).mono
        fun x hx => hx.differentiableAt one_ne_zero)
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp hs
  refine ⟨B, ?_⟩
  filter_upwards [closedBall_mem_nhds a hr] with x hx
  have hsub : closedBall a ‖x-a‖ ⊆ closedBall a r :=
    closedBall_subset_closedBall (by simpa only [mem_closedBall,dist_eq_norm] using hx)
  have hbound (y : V) (hy : y ∈ closedBall a ‖x-a‖) :
      ‖fderiv ℝ F y - fderiv ℝ F a‖ ≤ B * ‖x-a‖ := by
    rw [← dist_eq_norm]
    apply (hB.dist_le_mul y (h (hsub hy)).1 a (mem_of_mem_nhds hU)).trans
    exact mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) B.coe_nonneg
  rw [sq,← mul_assoc]
  exact (convex_closedBall a ‖x-a‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy => (h (hsub hy)).2) hbound (mem_closedBall_self (norm_nonneg _))
    (by rw [mem_closedBall,dist_eq_norm])

/-- An inverse estimate along a geometric sequence suffices for injectivity. -/
theorem injective_of_decay (hf : ContDiffAt ℝ ∞ F a)
    {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (h : ∀ᶠ x in 𝓝 a, ∀ k : ℕ, ‖F x - F a‖ ≤ R*(1/4096)^k →
      ‖x-a‖ ≤ M*(1/128)^k) : Function.Injective (fderiv ℝ F a) := by
  apply (injective_iff_map_eq_zero (fderiv ℝ F a)).mpr
  intro v hv
  by_contra hne
  obtain ⟨B,hB⟩ := quadratic_error hf
  obtain ⟨r,hr,hx⟩ := nhds_basis_closedBall.mem_iff.mp (hB.and h)
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), t*‖v‖ < r ∧ B*(t*‖v‖)^2 < R := by
    have hc : Continuous (fun t : ℝ => t*‖v‖) := by fun_prop
    have hd : Continuous (fun t : ℝ => B*(t*‖v‖)^2) := by fun_prop
    exact (hc.continuousAt.eventually_lt continuousAt_const (by simpa using hr)).and
      (hd.continuousAt.eventually_lt continuousAt_const (by simpa using hR))
  obtain ⟨t,ht,ht',ht''⟩ := (eventually_mem_nhdsWithin.and
    (hs.filter_mono (nhdsWithin_le_nhds (s:=Ioi 0)))).exists
  have ht₀ : 0 < t := ht
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < t*‖v‖/M by positivity)
    (show (1:ℝ)/2 < 1 by norm_num)
  let x := a + (t*(1/64)^k) • v
  have hnorm : ‖x-a‖ = (t*‖v‖)*(1/64)^k := by
    unfold x
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    ring
  have hx' : x ∈ closedBall a r := by
    rw [mem_closedBall,dist_eq_norm,hnorm]
    exact (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans ht'.le
  obtain ⟨hq,hi⟩ := hx hx'
  have he : fderiv ℝ F a (x-a) = 0 := by simp [x,hv]
  rw [he,sub_zero,hnorm,mul_pow,← pow_mul,mul_comm k, pow_mul,
    show ((1:ℝ)/64)^2 = 1/4096 by norm_num,← mul_assoc] at hq
  have hi' := hi k (hq.trans (mul_le_mul_of_nonneg_right ht''.le (by positivity)))
  rw [hnorm] at hi'
  have hh := mul_lt_mul_of_pos_right ((lt_div_iff₀ hM).mp hk)
    (show 0 < ((1:ℝ)/64)^k by positivity)
  rw [mul_comm _ M,mul_assoc,← mul_pow,show (1:ℝ)/2*(1/64) = 1/128 by norm_num] at hh
  exact hh.not_ge hi'

end KahlerRigidity.RealInverse
