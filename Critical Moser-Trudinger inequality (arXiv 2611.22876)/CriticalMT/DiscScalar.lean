import CriticalMT.Testing

/-! # From a weak disc estimate to the two-level test -/
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace CriticalMT

theorem disc_scalar {b V M r : ℝ} (hb : 0 < b)
    (h : ∀ s ∈ Ioo 0 b, ∃ m : ℝ, 0 ≤ m ∧ s * m ≤ M ∧
      ∀ t : ℝ, 0 < t → m ≤ t → V ≤ Real.exp 1 * Real.exp (-s/t)) :
    V ≤ Real.exp (1 + r^2*M - (1+1)*r*b) := by
  have ht : Tendsto (fun ε : ℝ => Real.exp (1 +
      r^2*(M + (b-ε)*ε) - (1+1)*r*(b-ε))) (𝓝[>] 0)
      (𝓝 (Real.exp (1 + r^2*M - (1+1)*r*b))) := by
    have hc : Continuous (fun ε : ℝ => Real.exp (1 +
      r^2*(M + (b-ε)*ε) - (1+1)*r*(b-ε))) := by fun_prop
    simpa using hc.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)] with ε hε hεb
  change 0 < ε at hε
  change ε < b at hεb
  let s := b-ε
  have hs : 0 < s := sub_pos.mpr hεb
  obtain ⟨m, hm, hM, hv⟩ := h s ⟨hs, sub_lt_self b hε⟩
  have hp : 0 < m + ε := by positivity
  refine (hv (m+ε) hp (le_add_of_nonneg_right hε.le)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have hq : -s / (m+ε) ≤ r^2*(s*(m+ε)) - 2*r*s := by
    rw [div_le_iff₀ hp]
    linarith only [mul_nonneg hs.le (sq_nonneg (r*(m+ε)-1))]
  have hcost : r^2*(s*(m+ε)) ≤ r^2*(M+s*ε) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  change 1 + -s / (m+ε) ≤ 1 + r^2*(M+s*ε) - (1+1)*r*s
  linarith

theorem mass_from_cross {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {u : α → ℝ} {s : ℝ} (hs : 0 < s) (ha : ∀ᵐ x ∂μ, u x ≤ -s)
    {E : ℝ≥0∞} (he : E ≠ ⊤)
    (h : (∫⁻ x, ENNReal.ofReal (-u x) ∂μ) ≤ E) : s * (μ univ).toReal ≤ E.toReal := by
  have hm : (∫⁻ _x, ENNReal.ofReal s ∂μ) ≤ E := by
    refine (lintegral_mono_ae ?_).trans h
    filter_upwards [ha] with x hx
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [lintegral_const] at hm
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.le] using ENNReal.toReal_mono he hm

end CriticalMT

