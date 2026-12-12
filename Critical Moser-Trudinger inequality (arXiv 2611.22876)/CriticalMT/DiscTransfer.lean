import KEBall.SphereMeasure
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Passage of the disc sublevel bound to decreasing limits -/

set_option autoImplicit false

open Filter KEBall MeasureTheory Metric Set
open scoped ENNReal Topology

namespace CriticalMT

theorem disc_volume_dilate {S : Set (E 1)} (hS : MeasurableSet S)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    (volume0 1 S).toReal ≤ (volume0 1 ((fun x : E 1 => r • x) ⁻¹' S)).toReal := by
  let T := (fun x : E 1 => r • x) ⁻¹' S
  have hT : MeasurableSet T :=
    (show Continuous (fun x : E 1 => r • x) by fun_prop).measurable hS
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (E 1))
    (S.indicator (fun _ => (1 : ℝ))) r (hR := hr.le)
  have heq : (fun x : E 1 => S.indicator (fun _ => (1 : ℝ)) (r • x)) =
      T.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : r • x ∈ S <;> simp [T, hx]
  rw [heq, integral_indicator hT, integral_indicator hS] at h
  simp only [setIntegral_const, finrank_E, smul_eq_mul, mul_one] at h
  simp only [volume0, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  change volume.real S ≤ volume.real T
  rw [h]
  exact le_mul_of_one_le_left measureReal_nonneg
    ((one_le_inv₀ (by positivity)).mpr (pow_le_one₀ hr.le hr₁.le))

theorem disc_bound_limit {u : E 1 → ℝ} {t b : ℝ} (ht : 0 < t)
    {S : Set (E 1)} (hS : MeasurableSet S) (hSB : S ⊆ unitBall 1)
    (hsub : ∀ x ∈ S, u x ≤ -b)
    (happrox : ∀ δ : ℝ, 0 < δ → δ < b → ∃ q : ℕ → E 1 → ℝ,
      (∀ j, Continuous (q j)) ∧
      (∀ x ∈ S, Antitone (fun j => q j x)) ∧
      (∀ x ∈ S, Tendsto (fun j => q j x) atTop (𝓝 (u x))) ∧
      ∀ᶠ j in atTop, ∀ T : Set (E 1), MeasurableSet T → T ⊆ S →
        (∀ x ∈ T, q j x + δ ≤ -(b-2*δ)) →
        (volume0 1 T).toReal ≤ Real.exp 1 * Real.exp (-(b-2*δ) / (t+δ))) :
    (volume0 1 S).toReal ≤ Real.exp 1 * Real.exp (-b / t) := by
  have hfin : volume0 1 S ≤ 1 := (measure_mono hSB).trans_eq (volume0_unitBall 1 (by decide))
  by_cases hb : 0 < b
  case neg =>
    have h₁ : (volume0 1 S).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hfin
    have h₂ := Real.one_le_exp (x := -b / t)
      (div_nonneg (neg_nonneg.mpr (le_of_not_gt hb)) ht.le)
    exact h₁.trans (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) h₂)
  have hc : Tendsto (fun δ : ℝ => Real.exp 1 * Real.exp (-(b-2*δ) / (t+δ))) (𝓝[>] 0)
      (𝓝 (Real.exp 1 * Real.exp (-b / t))) := by
    have h : ContinuousAt (fun δ : ℝ => Real.exp 1 * Real.exp (-(b-2*δ) / (t+δ))) 0 := by
      fun_prop (disch := simp [ht.ne'])
    simpa using h.continuousWithinAt (s := Ioi 0) |>.tendsto
  apply ge_of_tendsto hc
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hb)] with δ hδ hδb
  obtain ⟨q, hq, hanti, hlim, hbound⟩ := happrox δ hδ hδb
  let A (j : ℕ) := {x ∈ S | q j x + δ ≤ -(b-2*δ)}
  have hm (j : ℕ) : MeasurableSet (A j) :=
    hS.inter (measurableSet_le ((hq j).measurable.add_const _) measurable_const)
  have ha : Monotone A := by
    intro i j hij x hx
    exact ⟨hx.1, (add_le_add (hanti x hx.1 hij) le_rfl).trans hx.2⟩
  have hu : (⋃ j, A j) = S := by
    refine Subset.antisymm (iUnion_subset fun _ _ h => h.1) ?_
    intro x hx
    have hlt : u x + δ < -(b-2*δ) := by
      change 0 < δ at hδ
      linarith [hsub x hx]
    obtain ⟨j, hj⟩ := (((hlim x hx).add_const δ).eventually (gt_mem_nhds hlt)).exists
    exact mem_iUnion.mpr ⟨j, hx, le_of_lt hj⟩
  have hμ := tendsto_measure_iUnion_atTop (μ := volume0 1) ha
  rw [hu] at hμ
  apply le_of_tendsto (ENNReal.tendsto_toReal (hfin.trans_lt ENNReal.one_lt_top).ne |>.comp hμ)
  filter_upwards [hbound] with j hj
  exact hj (A j) (hm j) (fun _ h => h.1) (fun _ h => h.2)

end CriticalMT

