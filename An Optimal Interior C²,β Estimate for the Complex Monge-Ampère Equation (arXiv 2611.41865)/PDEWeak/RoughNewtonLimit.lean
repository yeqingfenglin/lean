import InteriorCMA.Endpoint
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Convergence of the regularized Newton potentials

The Newton power dominates all kernels simultaneously off the pole.
It is locally integrable in real dimension d since the singularity has
order d - 2. Restricting this majorant to a fixed ball also gives a
bound uniform in the centre and the cutoff density.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
open Metric Set MeasureTheory Filter
open scoped Topology
open PshLines.FirstPass (ComplexModel)
open InteriorCMA.Annuli InteriorCMA.Poisson
noncomputable section
namespace PDEWeak.RoughNewton

variable {n : ℕ} {A B : ℝ}
local notation "X" => ComplexModel n
local notation "d" => Module.finrank ℝ (ComplexModel n)
variable {o : ComplexModel n} {v : ComplexModel n → ℝ}

private theorem dim_gt_two (hn : 2 ≤ n) : 2 < d := by
  rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
  simp [ComplexModel]
  omega

private def majorant (R C : ℝ) : X → ℝ :=
  (ball (0 : X) R).indicator (fun z => C * ‖z‖ ^ (2 - (d : ℝ)))

private theorem majorant_integrable (hn : 2 ≤ n) (R C : ℝ) :
    Integrable (majorant (n := n) R C) volume := by
  apply IntegrableOn.integrable_indicator _ measurableSet_ball
  have hd := dim_gt_two hn
  apply integrableOn_ball_of_norm_le_rpow (by omega)
    (C := |C|) (α := (d : ℝ) - 2) (by linarith)
  · filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
      neg_sub]
  · apply Measurable.aestronglyMeasurable
    fun_prop

private theorem majorant_nonneg {C : ℝ} (hC : 0 ≤ C) (R : ℝ) (z : X) :
    0 ≤ majorant R C z := by
  exact indicator_nonneg (fun y _ => mul_nonneg hC (Real.rpow_nonneg (norm_nonneg y) _)) _

private theorem kernel_dominated (hn : 2 ≤ n) (hB : 0 ≤ B) (x : X)
    (hb : ∀ᵐ y, |v y| ≤ B) (hsupp : Function.support v ⊆ ball o (3/2))
    {R C : ℝ} (hR : dist x o + 3/2 ≤ R) (hC : 0 ≤ C) {k : X → ℝ}
    (hk : ∀ z, z ≠ 0 → |k z| ≤ C * ‖z‖ ^ (2 - (d : ℝ))) :
    ∀ᵐ y, ‖v y * k (x - y)‖ ≤ majorant R (B * C) (x - y) := by
  let _ : NeZero n := ⟨by omega⟩
  filter_upwards [hb, volume.ae_ne x] with y hy hyx
  by_cases hz : v y = 0
  · rw [hz, zero_mul, norm_zero]
    exact majorant_nonneg (mul_nonneg hB hC) _ _
  have hm : x - y ∈ ball (0 : X) R := by
    rw [mem_ball_zero_iff, ← dist_eq_norm]
    linarith [dist_triangle x o y, dist_comm o y, mem_ball.mp (hsupp hz)]
  rw [majorant, indicator_of_mem hm, Real.norm_eq_abs, abs_mul, mul_assoc]
  exact mul_le_mul hy (hk _ (sub_ne_zero.mpr hyx.symm)) (abs_nonneg _) hB

private theorem potential_size (z : X) :
    |2 * potential z| = |2 * (2 - (d : ℝ))⁻¹| * ‖z‖ ^ (2 - (d : ℝ)) := by
  rw [potential, ← mul_assoc, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]

private theorem regularized_size (hn : 2 ≤ n) (hA : 0 ≤ A)
    {p : X → ℝ} {s : ℝ} (hs : 0 < s)
    (hout : ∀ y, s ≤ ‖y‖ → p y = 2 * potential y)
    (hin : ∀ y ∈ ball (0 : X) s, |p y| ≤ A * (s^2 / s^d)) :
    ∀ z, z ≠ 0 → |p z| ≤ max A |2 * (2 - (d : ℝ))⁻¹| * ‖z‖ ^ (2 - (d : ℝ)) := by
  intro z hz
  rcases le_or_gt s ‖z‖ with h | h
  · rw [hout _ h, potential_size]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  apply (hin _ (mem_ball_zero_iff.mpr h)).trans
  have hd : (2 : ℝ) < d := by exact_mod_cast dim_gt_two hn
  have hpow : s ^ 2 / s ^ d ≤ ‖z‖ ^ (2 - (d : ℝ)) := by
    have hh := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz) h.le (sub_nonpos.mpr hd.le)
    rwa [Real.rpow_sub_natCast hs.ne', Real.rpow_two] at hh
  exact mul_le_mul (le_max_left _ _) hpow (by positivity) (hA.trans (le_max_left _ _))

/-- Absolute integrability at every observation point for a bounded cutoff density. -/
theorem integrable_potential (hn : 2 ≤ n) (hB : 0 ≤ B) (x : X)
    (hv : AEStronglyMeasurable v volume) (hb : ∀ᵐ y, |v y| ≤ B)
    (hsupp : Function.support v ⊆ ball o (3/2)) :
    Integrable (fun y => v y * (2 * potential (x - y))) volume := by
  let _ : Measure.IsNegInvariant (volume : Measure X) :=
    ⟨(LinearIsometryEquiv.neg ℝ (E := X)).measurePreserving.map_eq⟩
  have hi := majorant_integrable hn (dist x o + 3/2) (B * |2 * (2 - (d : ℝ))⁻¹|)
  apply (hi.comp_sub_left x).mono' (hv.mul _)
  · exact kernel_dominated hn hB x hb hsupp le_rfl (abs_nonneg _)
      (k := fun z => 2 * potential z) (fun z _ => (potential_size z).le)
  · apply Measurable.aestronglyMeasurable
    unfold potential
    fun_prop

/-- Regularization inside dyadic balls converges to the actual Newton convolution. -/
theorem tendsto_conv (hn : 2 ≤ n) (hB : 0 ≤ B) (hA : 0 ≤ A) {p : ℝ → X → ℝ}
    (hp : ∀ s, 0 < s → Continuous (p s))
    (hout : ∀ s, 0 < s → ∀ y, s ≤ ‖y‖ → p s y = 2 * potential y)
    (hin : ∀ s, 0 < s → ∀ y ∈ ball (0 : X) s, |p s y| ≤ A * (s^2 / s^d))
    (x : X) (hv : AEStronglyMeasurable v volume) (hb : ∀ᵐ y, |v y| ≤ B)
    (hsupp : Function.support v ⊆ ball o (3/2)) :
    Tendsto (fun j => conv (p (scale j)) v x) atTop
      (𝓝 (conv (fun y => 2 * potential y) v x)) := by
  let _ : NeZero n := ⟨by omega⟩
  let _ : Measure.IsNegInvariant (volume : Measure X) :=
    ⟨(LinearIsometryEquiv.neg ℝ (E := X)).measurePreserving.map_eq⟩
  let C := max A |2 * (2 - (d : ℝ))⁻¹|
  have hi := majorant_integrable hn (dist x o + 3/2) (B * C)
  simp only [conv, smul_eq_mul]
  apply tendsto_integral_of_dominated_convergence _ _ (hi.comp_sub_left x)
  · intro j
    have hs := (scale_bounds j).1
    exact kernel_dominated hn hB x hb hsupp le_rfl (hA.trans (le_max_left _ _))
      (k := p (scale j)) (regularized_size hn hA hs (hout _ hs) (hin _ hs))
  · have hs : Tendsto scale atTop (𝓝 0) := by
      unfold scale
      simpa only [zero_div] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
        (by norm_num) (by norm_num)).div_const (8:ℝ)
    filter_upwards [volume.ae_ne x] with y hyx
    apply tendsto_const_nhds.congr'
    filter_upwards [hs.eventually (gt_mem_nhds (norm_pos_iff.mpr
      (sub_ne_zero.mpr hyx.symm)))] with j hj
    rw [hout _ (scale_bounds j).1 _ hj.le]
  · intro j
    exact hv.mul ((hp _ (scale_bounds j).1).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable

private theorem bound_of_power (hn : 2 ≤ n) (hB : 0 ≤ B) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (o : X) (v p : X → ℝ), (∀ᵐ y, |v y| ≤ B) →
      Function.support v ⊆ ball o (3/2) →
      (∀ z, z ≠ 0 → |p z| ≤ D * ‖z‖ ^ (2 - (d : ℝ))) →
      ∀ x ∈ ball o (5/4), |conv p v x| ≤ C := by
  let _ : Measure.IsNegInvariant (volume : Measure X) :=
    ⟨(LinearIsometryEquiv.neg ℝ (E := X)).measurePreserving.map_eq⟩
  let g := majorant (n := n) 3 (B * D)
  have hi : Integrable g volume := majorant_integrable hn _ _
  refine ⟨∫ z, g z, integral_nonneg (majorant_nonneg (mul_nonneg hB hD) 3), ?_⟩
  intro o v p hb hsupp hp x hx
  rw [← integral_sub_left_eq_self g volume x, ← Real.norm_eq_abs]
  simp only [conv, smul_eq_mul]
  exact norm_integral_le_of_norm_le (hi.comp_sub_left x)
    (kernel_dominated hn hB x hb hsupp (by linarith [mem_ball.mp hx] : dist x o + 3/2 ≤ 3)
      hD hp)

/-- A common interior bound depending only on the dimension and the density bound. -/
theorem conv_bound (hn : 2 ≤ n) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (o : X) (v : X → ℝ), (∀ᵐ y, |v y| ≤ B) →
      Function.support v ⊆ ball o (3/2) → ∀ x ∈ ball o (5/4),
      |conv (fun y => 2 * potential y) v x| ≤ C := by
  obtain ⟨C,hC,h⟩ := bound_of_power hn hB (abs_nonneg (2 * (2 - (d : ℝ))⁻¹))
  exact ⟨C,hC,fun o v hb hsupp =>
    h o v _ hb hsupp (fun z _ => (potential_size z).le)⟩

/-- A common interior bound for all regularizations, independent of their radii. -/
theorem uniform_conv_bound (hn : 2 ≤ n) (hB : 0 ≤ B) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (o : X) (v p : X → ℝ) (s : ℝ), 0 < s →
      (∀ᵐ y, |v y| ≤ B) → Function.support v ⊆ ball o (3/2) →
      (∀ y, s ≤ ‖y‖ → p y = 2 * potential y) →
      (∀ y ∈ ball (0 : X) s, |p y| ≤ A * (s^2 / s^d)) →
      ∀ x ∈ ball o (5/4), |conv p v x| ≤ C := by
  obtain ⟨C,hC,h⟩ := bound_of_power hn hB (hA.trans (le_max_left A |2 * (2 - (d : ℝ))⁻¹|))
  exact ⟨C,hC,fun o v p s hs hb hsupp hout hin =>
    h o v p hb hsupp (regularized_size hn hA hs hout hin)⟩

end PDEWeak.RoughNewton
