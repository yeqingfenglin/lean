import CriticalMT.WeakLayer

/-!
# Comparison with a continuous barrier in the finite-energy class

For each fixed approximant, keep the error integrated against volume
while passing to the limit in the mixed term. Energy convergence forces
this error to vanish, so the approximant dominates the barrier everywhere.
-/
set_option autoImplicit false
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions Topology ENNReal
open KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger PshLines
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocallyBoundedPshOn)
noncomputable section
namespace CriticalMT.Weak
variable {n : ℕ} {u : ComplexModel n → EReal} {v w : ComplexModel n → ℝ}

private theorem split_at (μ : Measure (ComplexModel n))
    (hμ : μ (complexUnitBall n : Set (ComplexModel n))ᶜ = 0)
    (hw : IsE0 (complexUnitBall n) w) (hv : IsE0 (complexUnitBall n) v) (hn : 0 < n) :
    (∫⁻ x, ENNReal.ofReal (-max (w x) (v x)) ∂μ) +
      (∫⁻ x, ENNReal.ofReal (v x - w x) ∂μ) = ∫⁻ x, ENNReal.ofReal (-w x) ∂μ := by
  have hb : ∀ᵐ x ∂μ, x ∈ complexUnitBall n := by rwa [ae_iff]
  have hm : AEMeasurable (fun x => ENNReal.ofReal (-max (w x) (v x))) μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem hb]
    apply aemeasurable_restrict_of_measurable_subtype (complexUnitBall n).isOpen.measurableSet
    exact (measurable_subtype_of_locallyBoundedPsh
      (locallyBoundedPsh_max hw.locallyBoundedPsh hv.locallyBoundedPsh)).neg.ennreal_ofReal
  rw [← lintegral_add_left' hm]
  apply lintegral_congr_ae
  filter_upwards [hb] with x hx
  rcases le_total (w x) (v x) with h|h
  · rw [max_eq_right h, ← ENNReal.ofReal_add (neg_nonneg.mpr (hv.nonpositive_unitBall hn x hx))
      (sub_nonneg.mpr h)]
    ring_nf
  rw [max_eq_left h,ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), add_zero]

private theorem energy_error (hn : 0 < n) (hu : IsE1 (complexUnitBall n) u)
    (p : E1Approximation (complexUnitBall n) u)
    (hv : IsE0 (complexUnitBall n) v) (ρ : Measure (ComplexModel n))
    (hle : domainMA hu + ρ ≤ topMeasure hv.locallyBoundedPsh) (N : ℕ) :
    (∫⁻ x, ENNReal.ofReal (-p.term N x) ∂domainMA hu) +
      (∫⁻ x, ENNReal.ofReal (v x - p.term N x) ∂ρ) ≤ energy hu := by
  let A := ∫⁻ x, ENNReal.ofReal (v x - p.term N x) ∂topMeasure hv.locallyBoundedPsh
  let w (i : ℕ) (x) := max (p.term i x) (v x)
  have hw (i : ℕ) : IsE0 (complexUnitBall n) (w i) :=
    (p.term_mem i).of_ge hn
      (locallyBoundedPsh_max (p.term_mem i).locallyBoundedPsh hv.locallyBoundedPsh)
      (fun x hx => max_le ((p.term_mem i).nonpositive_unitBall hn x hx)
        (hv.nonpositive_unitBall hn x hx)) (fun _ _ => le_max_left _ _)
  have hj (j : ℕ) (hj : N ≤ j) :
      (∫⁻ x, ENNReal.ofReal (-w j x) ∂topMeasure (p.term_mem j).locallyBoundedPsh) + A ≤ energy hu := by
    have h := p.term_mem j
    have hdom : ∀ᵐ x ∂topMeasure hv.locallyBoundedPsh, x ∈ complexUnitBall n := by
      rw [ae_iff]; exact topMeasure_compl hv.locallyBoundedPsh
    have hcmp : A ≤ ∫⁻ x, ENNReal.ofReal (v x - p.term j x) ∂topMeasure h.locallyBoundedPsh := by
      apply le_trans _ (layer_comparison hn h hv)
      apply lintegral_mono_ae
      filter_upwards [hdom] with x hx
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (p.antitone x hx hj) _)
    rw [energy_eq_iSup hn hu p]
    exact (add_le_add le_rfl hcmp).trans
      ((split_at _ (topMeasure_compl h.locallyBoundedPsh) h hv hn).le.trans
        (le_iSup (fun i => boundedEnergy (p.term_mem i)) j))
  have hAE : A ≤ energy hu := le_add_self.trans (hj N le_rfl)
  have ha : A ≠ ⊤ := (hAE.trans_lt (energy_lt_top hn hu)).ne
  have hbound :
      (∫⁻ x, ENNReal.ofReal (-w N x) ∂domainMA hu) ≤ energy hu - A := by
    apply lintegral_energy_le_of_cutoff_bound (domainMA_compl hu)
    intro χ hχ
    apply le_of_tendsto (tendsto_cutoff_crossEnergy hn (R := 1) (by exact Subset.rfl) hu p (hw N)
      χ (fun x => (hχ x).1))
    filter_upwards [eventually_ge_atTop (N)] with j hj'
    apply ENNReal.le_sub_of_add_le_right ha
    refine le_trans (add_le_add ?_ le_rfl) (hj j hj')
    apply lintegral_mono_ae
    have hdom : ∀ᵐ x ∂topMeasure (p.term_mem j).locallyBoundedPsh, x ∈ complexUnitBall n := by
      rw [ae_iff]; exact topMeasure_compl (p.term_mem j).locallyBoundedPsh
    filter_upwards [hdom] with x hx
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_of_le_one_left (neg_nonneg.mpr ((hw N).nonpositive_unitBall hn x hx)) (hχ x).2).trans
      (neg_le_neg (max_le_max_right _ (p.antitone x hx hj')))
  have hA : (∫⁻ x, ENNReal.ofReal (v x - p.term N x) ∂domainMA hu) +
      (∫⁻ x, ENNReal.ofReal (v x - p.term N x) ∂ρ) ≤ A := by
    rw [← lintegral_add_measure]
    exact lintegral_mono' hle le_rfl
  rw [← split_at _ (domainMA_compl hu) (p.term_mem N) hv hn,add_assoc]
  exact (add_le_add le_rfl hA).trans ((ENNReal.le_sub_iff_add_le_right ha hAE).mp hbound)

theorem barrier_le (hn : 0 < n) (hu : IsE1 (complexUnitBall n) u)
    (hv : IsE0 (complexUnitBall n) v) (hc : Continuous v)
    (hle : domainMA hu + volume.restrict (complexUnitBall n : Set (ComplexModel n)) ≤
      topMeasure hv.locallyBoundedPsh) :
    ∀ x ∈ complexUnitBall n, (v x : EReal) ≤ u x := by
  obtain ⟨p⟩ := hu.2
  let ρ := volume.restrict (complexUnitBall n : Set (ComplexModel n))
  have hb : ∀ᵐ x ∂domainMA hu, x ∈ complexUnitBall n := by
    rw [ae_iff]; exact domainMA_compl hu
  have hm (i) : AEMeasurable (fun x => ENNReal.ofReal (-p.term i x)) (domainMA hu) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hb]
    apply aemeasurable_restrict_of_measurable_subtype (complexUnitBall n).isOpen.measurableSet
    exact (measurable_subtype_of_locallyBoundedPsh
      (p.term_mem i).locallyBoundedPsh).neg.ennreal_ofReal
  have hlim : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (-p.term i x) ∂domainMA hu)
      atTop (𝓝 (energy hu)) := by
    change Tendsto _ _ (𝓝 (∫⁻ x, (-u x).toENNReal ∂domainMA hu))
    apply lintegral_tendsto_of_tendsto_of_monotone hm
    · filter_upwards [hb] with x hx
      exact fun _ _ hij => ENNReal.ofReal_le_ofReal (neg_le_neg (p.antitone x hx hij))
    filter_upwards [hb,domainMA_ae_finite hu] with x hx hx'
    have ht : Tendsto (fun i => p.term i x) atTop (𝓝 (u x).toReal) := by
      simpa only [Function.comp_def,EReal.toReal_coe] using
        (EReal.tendsto_toReal (hu.1 x hx).ne_top hx').comp (p.pointwise x hx)
    have ht' := ENNReal.tendsto_ofReal ht.neg
    rw [← EReal.real_coe_toENNReal,EReal.coe_neg,EReal.coe_toReal (hu.1 x hx).ne_top hx'] at ht'
    exact ht'
  intro x hx
  apply ge_of_tendsto' (p.pointwise x hx)
  intro i
  let A := ∫⁻ y, ENNReal.ofReal (v y - p.term i y) ∂ρ
  have h0 : energy hu + A ≤ energy hu := by
    apply le_of_tendsto (hlim.add (tendsto_const_nhds (x := A)))
    filter_upwards [eventually_ge_atTop i] with j hj
    refine le_trans (add_le_add le_rfl ?_) (energy_error hn hu p hv ρ hle j)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (complexUnitBall n).isOpen.measurableSet] with y hy
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (p.antitone y hy hj) _)
  have hz : A = 0 := by
    apply nonpos_iff_eq_zero.mp
    apply (ENNReal.add_le_add_iff_left (energy_lt_top hn hu).ne).mp
    rwa [add_zero]
  have hm' : AEMeasurable (fun y => ENNReal.ofReal (v y - p.term i y)) ρ := by
    apply aemeasurable_restrict_of_measurable_subtype (complexUnitBall n).isOpen.measurableSet
    exact ((hc.measurable.comp measurable_subtype_coe).sub
      (measurable_subtype_of_locallyBoundedPsh (p.term_mem i).locallyBoundedPsh)).ennreal_ofReal
  have ha : ∀ᵐ y ∂volume.restrict (complexUnitBall n : Set (ComplexModel n)), v y ≤ p.term i y := by
    filter_upwards [(lintegral_eq_zero_iff' hm').mp hz] with y hy
    exact sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hy)
  rw [ae_restrict_iff' (complexUnitBall n).isOpen.measurableSet,ae_iff] at ha
  simp only [Classical.not_imp,not_le] at ha
  have ho : IsOpen {y ∈ complexUnitBall n | p.term i y < v y} := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz'
    obtain ⟨r,h1,h2⟩ := exists_between hz'.2
    have hi := (p.term_mem i).psh.upperSemicontinuousOn z hz'.1 (r:EReal)
      (EReal.coe_lt_coe_iff.mpr h1)
    rw [(complexUnitBall n).isOpen.nhdsWithin_eq hz'.1] at hi
    filter_upwards [(complexUnitBall n).isOpen.mem_nhds hz'.1,hi,
      (hc.continuousAt (x := z)).eventually (lt_mem_nhds h2)] with y hy hy' hy''
    exact ⟨hy,(EReal.coe_lt_coe_iff.mp hy').trans hy''⟩
  exact EReal.coe_le_coe_iff.mpr (le_of_not_gt fun h => (ho.measure_pos volume ⟨x,hx,h⟩).ne' ha)

end CriticalMT.Weak
