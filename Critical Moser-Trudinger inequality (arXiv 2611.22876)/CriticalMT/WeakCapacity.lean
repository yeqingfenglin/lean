import CriticalMT.DomainMeasure
import CriticalMT.CapacitySharp

/-!
# A sublevel comparison for singular potentials

Carry the comparison against a bounded capacity test out before taking
limits. A separate, fixed truncation controls the part of the energy
below the threshold. This avoids any boundary regularity assumption
on a singular potential.
-/
set_option autoImplicit false
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions Topology ENNReal
open KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger PshLines
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocallyBoundedPshOn)
noncomputable section
namespace CriticalMT.Weak
variable {n : ℕ} {Ω : Opens (ComplexModel n)} {R : ℝ}
  {u : ComplexModel n → EReal} {v w : ComplexModel n → ℝ}

theorem tendsto_cutoff_crossEnergy (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R) (hu : IsE1 Ω u)
    (p : E1Approximation Ω u) (hv : IsE0 Ω v)
    (χ : 𝓓(Ω, ℝ)) (hχ : ∀ x, 0 ≤ χ x) :
    Tendsto (fun j => ∫⁻ x, ENNReal.ofReal (χ x * -v x) ∂
        topMeasure (p.term_mem j).locallyBoundedPsh) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (χ x * -v x) ∂domainMA hu)) := by
  let μ := domainMA hu
  have hnonneg (ρ : Measure (ComplexModel n))
      (hρ : ρ (Ω : Set (ComplexModel n))ᶜ = 0) :
      0 ≤ᵐ[ρ] fun x => -(χ x * v x) := by
    have hdom : ∀ᵐ x ∂ρ, x ∈ Ω := by rwa [ae_iff]
    filter_upwards [hdom] with x hx
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hχ x) (nonpositive_bounded hn hΩ hv x hx))
  have hval (ρ : Measure (ComplexModel n))
      (hρ : ρ (Ω : Set (ComplexModel n))ᶜ = 0)
      (hi : Integrable (fun x => χ x * v x) ρ) :
      (∫⁻ x, ENNReal.ofReal (χ x * -v x) ∂ρ) =
        ENNReal.ofReal (-(∫ x, χ x * v x ∂ρ)) := by
    simpa only [Pi.neg_apply, mul_neg, integral_neg] using
      (ofReal_integral_eq_lintegral_ofReal hi.neg (hnonneg ρ hρ)).symm
  rw [hval μ (domainMA_compl hu)
    (integrable_test_mul_domainMA hn hΩ hu hv.locallyBoundedPsh χ)]
  apply (ENNReal.tendsto_ofReal (tendsto_weighted_domainMA hn hΩ hu p hv.locallyBoundedPsh χ).neg).congr
  intro j
  exact (hval _ (topMeasure_compl (p.term_mem j).locallyBoundedPsh)
    (integrable_test_mul_topMeasure hv.locallyBoundedPsh (p.term_mem j).locallyBoundedPsh χ)).symm


variable {K : Set (ComplexModel n)} {t d : ℝ}

def below (u : ComplexModel n → EReal) (s : ℝ) :=
  {x ∈ complexUnitBall n | u x < ((-s : ℝ) : EReal)}

theorem below_open {u : ComplexModel n → EReal} (hu : PlurisubharmonicOn u (complexUnitBall n)) (s : ℝ) :
    IsOpen (below u s) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hi := hu.upperSemicontinuousOn x hx.1 ((-s : ℝ) : EReal) hx.2
  rw [(complexUnitBall n).isOpen.nhdsWithin_eq hx.1] at hi
  filter_upwards [(complexUnitBall n).isOpen.mem_nhds hx.1,hi] with z hz h
  exact ⟨hz,h⟩

private theorem comparison (hw : IsE0 (complexUnitBall n) w)
    (hv : IsLocallyBoundedPshOn (complexUnitBall n) v)
    (hb : ∀ x ∈ complexUnitBall n, -1 ≤ v x ∧ v x ≤ 0)
    (ht : 0 < t) (hd : 0 < d)
    (hK : K ⊆ below (fun z => (w z : EReal)) (t+2*d)) :
    ENNReal.ofReal d * (ENNReal.ofReal (d^n) * topMeasure hv K) ≤
      ∫⁻ x, ENNReal.ofReal (-w x - t) ∂topMeasure hw.locallyBoundedPsh := by
  let q (x) := d * v x + -(t+d)
  let hq := locallyBoundedPsh_add_const (locallyBoundedPsh_const_mul hv hd) (-(t+d))
  let A := {x ∈ complexUnitBall n | w x < q x}
  have hKA : K ⊆ A := by
    intro x hx
    have hx' := hK hx
    have hl : w x < -(t+2*d) := EReal.coe_lt_coe_iff.mp hx'.2
    exact ⟨hx'.1,by unfold q; nlinarith [(hb x hx'.1).1]⟩
  have hcmp : topMeasure hq A ≤ topMeasure hw.locallyBoundedPsh A := by
    apply topMeasure_comparison hw.locallyBoundedPsh hq hw.finiteMass
    intro ε hε
    obtain ⟨L,hL,hLB,hnear⟩ := hw.exists_compact_sublevel (isCompact_closure_complexUnitBall n) hε
    refine ⟨L,hL,hLB,fun x hx => ?_⟩
    linarith [hnear x hx,mul_nonpos_of_nonneg_of_nonpos hd.le (hb x hx.1).2]
  have hg : ENNReal.ofReal (d^n) * topMeasure hv K ≤ topMeasure hw.locallyBoundedPsh A := by
    refine le_trans ?_ ((measure_mono hKA).trans hcmp)
    rw [show topMeasure hq = _ from topMeasure_add_const (locallyBoundedPsh_const_mul hv hd) _,
      topMeasure_const_mul hv hd,Measure.smul_apply,smul_eq_mul]
  let S := {x ∈ complexUnitBall n | w x < -(t+d)}
  have hAS : A ⊆ S := by
    intro x hx
    have h := hx.2
    change w x < d * v x + -(t+d) at h
    exact ⟨hx.1,by linarith [mul_nonpos_of_nonneg_of_nonpos hd.le (hb x hx.1).2]⟩
  have hm : MeasurableSet S := by
    have he : S = below (fun z => (w z : EReal)) (t+d) := by
      ext x
      exact and_congr_right fun _ => EReal.coe_lt_coe_iff.symm
    rw [he]
    exact (below_open hw.psh _).measurableSet
  refine (mul_le_mul_right (hg.trans (measure_mono hAS)) _).trans ?_
  rw [← Measure.restrict_apply_univ (μ := topMeasure hw.locallyBoundedPsh) S,← lintegral_const]
  refine le_trans (b := ∫⁻ x in S, ENNReal.ofReal (-w x - t) ∂topMeasure hw.locallyBoundedPsh)
    ?_ (lintegral_mono' Measure.restrict_le_self le_rfl)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hm] with x hx
  exact ENNReal.ofReal_le_ofReal (by linarith [show w x < -(t+d) from hx.2])


variable {u : ComplexModel n → EReal}

/-- Excess energy above a real level. -/
def tail (hu : IsE1 (complexUnitBall n) u) (t : ℝ) :=
  ∫⁻ x, ENNReal.ofReal (-(u x).toReal - t) ∂domainMA hu

theorem sign (hn : 0 < n) (hu : IsE1 (complexUnitBall n) u) :
    ∀ᵐ x ∂domainMA hu, (u x).toReal ≤ 0 := by
  have hb : ∀ᵐ x ∂domainMA hu, x ∈ complexUnitBall n := by
    rw [ae_iff]; exact domainMA_compl hu
  filter_upwards [hb,domainMA_ae_finite hu] with x hx hx'
  rw [← EReal.coe_le_coe_iff,EReal.coe_toReal (hu.1 x hx).ne_top hx',EReal.coe_zero]
  exact hu.nonpositive_unitBall hn x hx

theorem split (hn : 0 < n) (hu : IsE1 (complexUnitBall n) u) (ht : 0 < t) :
    (∫⁻ x, ENNReal.ofReal (-max (u x).toReal (-t)) ∂domainMA hu) + tail hu t = energy hu := by
  have hi := (domainEnergy_real hn (r₀ := 1) (by exact Subset.rfl) hu).1.neg
  have hm : AEMeasurable (fun x => (u x).toReal) (domainMA hu) := by
    simpa only [neg_neg] using
      (show AEMeasurable (fun x => -(-(u x).toReal)) (domainMA hu) from hi.aemeasurable)
  refine (tail_split _ hm (sign hn hu) ht.le).trans ?_
  have hb : ∀ᵐ x ∂domainMA hu, x ∈ complexUnitBall n := by
    rw [ae_iff]; exact domainMA_compl hu
  change _ = ∫⁻ x, (-u x).toENNReal ∂domainMA hu
  apply lintegral_congr_ae
  filter_upwards [hb,domainMA_ae_finite hu] with x hx hx'
  rw [← EReal.real_coe_toENNReal,EReal.coe_neg,EReal.coe_toReal (hu.1 x hx).ne_top hx']

theorem tail_le (hn : 0 < n) (hu : IsE1 (complexUnitBall n) u) (ht : 0 < t) :
    tail hu t ≤ energy hu := le_add_self.trans_eq (split hn hu ht)

theorem capacity_le_tail (hn : 0 < n) (hu : IsE1 (complexUnitBall n) u)
    (ht : 0 < t) (hd : 0 < d) (hK : IsCompact K) (hsub : K ⊆ below u (t+2*d))
    (hv : IsLocallyBoundedPshOn (complexUnitBall n) v)
    (hb : ∀ x ∈ complexUnitBall n, -1 ≤ v x ∧ v x ≤ 0) :
    ENNReal.ofReal d * (ENNReal.ofReal (d^n) * topMeasure hv K) ≤ tail hu t := by
  obtain ⟨p⟩ := hu.2
  let U (j : ℕ) := below (fun x => (p.term j x : EReal)) (t+2*d)
  have hmono : Monotone U := fun _ _ hij x hx =>
    ⟨hx.1,(EReal.coe_le_coe_iff.mpr (p.antitone x hx.1 hij)).trans_lt hx.2⟩
  have hcov : K ⊆ ⋃ j, U j := by
    intro x hx
    have hx' := hsub hx
    obtain ⟨j,hj⟩ := ((p.pointwise x hx'.1).eventually_lt_const hx'.2).exists
    exact mem_iUnion.mpr ⟨j,hx'.1,hj⟩
  obtain ⟨N,hN⟩ := hK.elim_directed_cover U
    (fun j => below_open (p.term_mem j).psh _) hcov hmono.directed_le
  let A := ENNReal.ofReal d * (ENNReal.ofReal (d^n) * topMeasure hv K)
  let w (i : ℕ) (x) := max (p.term i x) (-t)
  have hw (i : ℕ) : IsE0 (complexUnitBall n) (w i) :=
    (p.term_mem i).truncate (isCompact_closure_complexUnitBall n) (neg_lt_zero.mpr ht)
  have hj (j : ℕ) (hj : N ≤ j) :
      (∫⁻ x, ENNReal.ofReal (-w j x) ∂topMeasure (p.term_mem j).locallyBoundedPsh) + A ≤ energy hu := by
    have h := p.term_mem j
    have hdom : ∀ᵐ x ∂topMeasure h.locallyBoundedPsh, x ∈ complexUnitBall n := by
      rw [ae_iff]; exact topMeasure_compl h.locallyBoundedPsh
    have hsplit := tail_split _ (h.integrable_against_topMeasure h).aemeasurable
      (hdom.mono (h.nonpositive_unitBall hn)) ht.le
    rw [energy_eq_iSup hn hu p]
    exact (add_le_add le_rfl (comparison h hv hb ht hd (hN.trans (hmono hj)))).trans
      (hsplit.le.trans (le_iSup (fun i => boundedEnergy (p.term_mem i)) j))
  have hAE : A ≤ energy hu := le_add_self.trans (hj N le_rfl)
  have ha : A ≠ ⊤ := (hAE.trans_lt (energy_lt_top hn hu)).ne
  have hbound (i : ℕ) :
      (∫⁻ x, ENNReal.ofReal (-w i x) ∂domainMA hu) ≤ energy hu - A := by
    apply lintegral_energy_le_of_cutoff_bound (domainMA_compl hu)
    intro χ hχ
    apply le_of_tendsto (tendsto_cutoff_crossEnergy hn (R := 1) (by exact Subset.rfl) hu p (hw i)
      χ (fun x => (hχ x).1))
    filter_upwards [eventually_ge_atTop (max i N)] with j hj'
    apply ENNReal.le_sub_of_add_le_right ha
    refine le_trans (add_le_add ?_ le_rfl) (hj j (le_trans (le_max_right _ _) hj'))
    apply lintegral_mono_ae
    have hdom : ∀ᵐ x ∂topMeasure (p.term_mem j).locallyBoundedPsh, x ∈ complexUnitBall n := by
      rw [ae_iff]; exact topMeasure_compl (p.term_mem j).locallyBoundedPsh
    filter_upwards [hdom] with x hx
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_of_le_one_left (neg_nonneg.mpr ((hw i).nonpositive_unitBall hn x hx)) (hχ x).2).trans
      (neg_le_neg (max_le_max_right _ (p.antitone x hx (le_trans (le_max_left _ _) hj'))))
  have hdom : ∀ᵐ x ∂domainMA hu, x ∈ complexUnitBall n := by
    rw [ae_iff]; exact domainMA_compl hu
  have hm (i) : AEMeasurable (fun x => ENNReal.ofReal (-w i x)) (domainMA hu) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hdom]
    apply aemeasurable_restrict_of_measurable_subtype (complexUnitBall n).isOpen.measurableSet
    have hm' := (upperSemicontinuousOn_iff_restrict.mpr (hw i).psh.upperSemicontinuousOn).measurable
    simpa only [Function.comp_def,Set.domRestrict_apply,Pi.neg_apply,EReal.toReal_coe] using
      (measurable_ereal_toReal.comp hm').neg.ennreal_ofReal
  let L := ∫⁻ x, ENNReal.ofReal (-max (u x).toReal (-t)) ∂domainMA hu
  have hl : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (-w i x) ∂domainMA hu) atTop (𝓝 L) := by
    apply lintegral_tendsto_of_tendsto_of_monotone hm
    · filter_upwards [hdom] with x hx
      intro i j hij
      exact ENNReal.ofReal_le_ofReal (neg_le_neg (max_le_max_right _ (p.antitone x hx hij)))
    · filter_upwards [hdom,domainMA_ae_finite hu] with x hx hx'
      have htend := (EReal.tendsto_toReal (hu.1 x hx).ne_top hx').comp (p.pointwise x hx)
      have ht' : Tendsto (fun i => p.term i x) atTop (𝓝 (u x).toReal) := by
        simpa only [Function.comp_def,EReal.toReal_coe] using htend
      exact ENNReal.tendsto_ofReal (ht'.max (tendsto_const_nhds (x := -t))).neg
  have hL := le_of_tendsto' hl hbound
  have hLf : L ≠ ⊤ := (hL.trans_lt (lt_of_le_of_lt tsub_le_self (energy_lt_top hn hu))).ne
  apply (ENNReal.add_le_add_iff_left hLf).mp
  exact ((ENNReal.le_sub_iff_add_le_right ha hAE).mp hL).trans_eq (split hn hu ht).symm

end CriticalMT.Weak
