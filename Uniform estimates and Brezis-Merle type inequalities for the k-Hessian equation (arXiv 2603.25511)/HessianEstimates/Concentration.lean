import HessianEstimates.BrezisMerle
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Dirac

/-!
# Local integrability and concentration

The localization inputs are separated from the analytic argument. In the
second branch of Section 5 the non-integrability assertion about the *limit*
is an explicit input. No converse to Fatou's lemma is used.
-/

noncomputable section
namespace HessianEstimates
open MeasureTheory Set Filter
open scoped Topology ENNReal

variable {X I : Type*} [MeasurableSpace X] [TopologicalSpace X]
  {μ ν : Measure X} [IsFiniteMeasure μ] {k : ℕ} {T : Tests X I}
  {C α : ℝ} {f : X → ℝ} {K : Set X}

/-- A total mass below one gives an exponent strictly above α. The case
of zero mass is treated without dividing by the normalizing factor. -/
theorem ComparisonData.improved_exponent [Nonempty I] (D : ComparisonData X k T)
    (hk : 0 < k) (ha : 0 < α) (hC : μ.real univ ≤ C)
    (iso : ExpIsocapacity μ T C α (k : ℝ)⁻¹) (hm : D.limit.real univ < 1) :
    ∃ c : ℝ, 0 < c ∧ Integrable (fun x => Real.exp ((α + c) * (D.depth x).toReal)) μ := by
  rcases (measureReal_nonneg (μ := D.limit) (s := univ)).eq_or_lt with hz | hM
  · have he := D.zero_depth (μ := μ) hz.symm
      (fun A hA h => (iso A hA).resolve_right (fun hp => hp.1.ne' h))
    refine ⟨1, zero_lt_one, (integrable_const (1 : ℝ)).congr ?_⟩
    filter_upwards [he] with x hx
    simp [hx]
  have hs := D.scale_pos hM
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hs' : D.scale < 1 := Real.rpow_lt_one hM.le hm (inv_pos.mpr hk')
  obtain ⟨l, hl, hla⟩ := exists_between (mul_lt_of_lt_one_right ha hs')
  have hi := (D.brezis_merle hk hM hC ((mul_pos ha hs).trans hl) hla
    (inv_pos.mpr hk') iso).2.1
  rw [mul_inv_cancel₀ hk'.ne'] at hi
  refine ⟨l / D.scale - α, sub_pos.mpr ((lt_div_iff₀ hs).mpr hl), hi.congr ?_⟩
  filter_upwards with x
  rw [Real.rpow_one, add_sub_cancel, ComparisonData.normalized]
  congr 1
  ring

/-- The Green cutoffs, coincidence neighborhoods and localized potentials
used in the proof of Corollary 2.4. The final inequality is the comparison
of weighted Hessian measures from Lemma 2.5. -/
def Localization (μ ν : Measure X) (k : ℕ) (T : Tests X I) (f : X → ℝ) (x : X) : Prop :=
  ∃ η : ℕ → X → ℝ, (∀ j, Measurable (η j)) ∧ (∀ j y, η j y ∈ Icc (0 : ℝ) 1) ∧
    (∀ y, Tendsto (fun j => η j y) atTop (𝓝 (({x} : Set X).indicator (fun _ => 1) y))) ∧
    ∀ j, ∃ (D : ComparisonData X k T) (U : Set X), IsOpen U ∧ x ∈ U ∧
      (f =ᵐ[μ.restrict U] fun y => (D.depth y).toReal) ∧
      (∀ᵐ y ∂D.limit, η j y = 1) ∧ (∫ y, η j y ∂D.limit) ≤ ∫ y, η j y ∂ν

/-- Corollary 2.4 from the localization and isocapacitary inputs. -/
theorem local_exponential [Nonempty I] [MeasurableSingletonClass X] [IsFiniteMeasure ν]
    (hk : 0 < k) (ha : 0 < α) (hC : μ.real univ ≤ C)
    (iso : ExpIsocapacity μ T C α (k : ℝ)⁻¹)
    {x : X} (hν : ν {x} < 1) (loc : Localization μ ν k T f x) :
    ∃ (U : Set X) (c : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < c ∧
      IntegrableOn (fun y => Real.exp ((α + c) * f y)) U μ := by
  obtain ⟨η, hη, hr, ht, hloc⟩ := loc
  have hlim := tendsto_integral_of_dominated_convergence (μ := ν) (F := η)
    (f := ({x} : Set X).indicator (fun _ => 1)) (fun _ => 1)
    (fun j => (hη j).aestronglyMeasurable) (integrable_const _) (fun j => ae_of_all ν fun y => by
      rw [Real.norm_of_nonneg (hr j y).1]
      exact (hr j y).2) (ae_of_all ν ht)
  rw [integral_indicator (measurableSet_singleton x), setIntegral_const, smul_eq_mul, mul_one] at hlim
  have h1 : ν.real {x} < 1 := by
    simpa [measureReal_def] using (ENNReal.toReal_lt_toReal (measure_ne_top ν {x}) ENNReal.one_ne_top).mpr hν
  obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds h1)).exists
  obtain ⟨D, U, hU, hx, hEq, hOne, hcmp⟩ := hloc j
  have hm : D.limit.real univ < 1 := by
    rw [integral_congr_ae (show η j =ᵐ[D.limit] fun _ => 1 from hOne),
      integral_const, smul_eq_mul, mul_one] at hcmp
    exact hcmp.trans_lt hj
  obtain ⟨c, hc, hi⟩ := D.improved_exponent hk ha hC iso hm
  refine ⟨U, c, hU, hx, hc, hi.integrableOn.congr ?_⟩
  filter_upwards [hEq] with y hy
  rw [hy]

omit [IsFiniteMeasure μ] in
/-- A finite subcover supplies one common positive gain on a compact set. -/
theorem compact_exponential (hK : IsCompact K) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hloc : ∀ x ∈ K, ∃ (U : Set X) (c : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < c ∧
      IntegrableOn (fun y => Real.exp ((α + c) * f y)) U μ) :
    ∃ δ : ℝ, 0 < δ ∧ IntegrableOn (fun y => Real.exp ((α + δ) * f y)) K μ := by
  choose U c ho hx hc hi using fun x : K => hloc x x.property
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U ho
    (fun x h => mem_iUnion.mpr ⟨⟨x, h⟩, hx ⟨x, h⟩⟩)
  have he : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i ∈ s, δ < c i :=
    (eventually_all_finset s).mpr fun i _ => eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (hc i))
  obtain ⟨δ, hδ, hle⟩ := ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin).and he).exists
  refine ⟨δ, hδ, IntegrableOn.mono_set ?_ hs⟩
  apply integrableOn_finset_iUnion.mpr
  intro i hsi
  apply (hi i).integrable.mono_nonneg
    (measurable_const.mul hf |>.exp).aestronglyMeasurable (ae_of_all _ fun _ => (Real.exp_pos _).le)
  filter_upwards with y
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (add_le_add_right (hle i hsi).le α) (hn y))

omit [TopologicalSpace X] in
/-- A measure of total mass at most one with a unit atom is a Dirac mass. -/
theorem dirac_of_unit_atom [MeasurableSingletonClass X] (hν : ν univ ≤ 1)
    {x : X} (hx : 1 ≤ ν {x}) : ν = Measure.dirac x := by
  ext A hA
  by_cases ha : x ∈ A
  · rw [Measure.dirac_apply_of_mem ha]
    exact le_antisymm ((measure_mono (subset_univ _)).trans hν)
      (hx.trans (measure_mono (singleton_subset_iff.mpr ha)))
  rw [Measure.dirac_apply' _ hA, indicator_of_notMem ha]
  have hm : ν {x}ᶜ = 0 := by
    rw [measure_compl (measurableSet_singleton x)
      (((measure_mono (subset_univ _)).trans hν).trans_lt ENNReal.one_lt_top).ne,
      tsub_eq_zero_of_le (hν.trans hx)]
  apply measure_mono_null _ hm
  intro y hy hxy
  have he : y = x := hxy
  exact ha (he ▸ hy)

/-- Section 5, Case 2 after (5.7). The failure of integrability on the
compact set concerns the limiting potential itself. -/
theorem concentration [Nonempty I] [MeasurableSingletonClass X]
    (hK : IsCompact K) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hk : 0 < k) (ha : 0 < α) (hC : μ.real univ ≤ C)
    (iso : ExpIsocapacity μ T C α (k : ℝ)⁻¹) (hν : ν univ ≤ 1)
    (hloc : ∀ x ∈ K, ν {x} < 1 → Localization μ ν k T f x)
    (hdiv : ∀ δ : ℝ, 0 < δ → ¬IntegrableOn (fun y => Real.exp ((α + δ) * f y)) K μ) :
    ∃ x ∈ K, ν = Measure.dirac x := by
  let _ : IsFiniteMeasure ν := ⟨hν.trans_lt ENNReal.one_lt_top⟩
  by_contra! h
  obtain ⟨δ, hδ, hi⟩ := compact_exponential (μ := μ) (α := α) hK hf hn (by
    intro x hx
    have hatom : ν {x} < 1 := lt_of_not_ge (fun he => h x hx (dirac_of_unit_atom hν he))
    exact local_exponential hk ha hC iso hatom (hloc x hx hatom))
  exact hdiv δ hδ hi

end HessianEstimates

