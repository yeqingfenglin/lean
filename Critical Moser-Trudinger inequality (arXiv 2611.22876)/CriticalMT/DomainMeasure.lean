import CriticalMT.DomainLimit

/-!
# Monge–Ampère measures of finite-energy potentials on bounded open sets

Adapted from KEBall.CegrellTruncatedLimit, CegrellMeasure,
CegrellBoundedEnergy and CegrellEnergyConvergence (Apache 2.0).
The ball is replaced throughout by an arbitrary bounded open set.
The measure itself and its compatibility on strict superlevel sets
need no choice of an enclosing radius.
-/

set_option autoImplicit false

open Filter MeasureTheory Set TopologicalSpace Metric
open scoped Distributions ENNReal Topology
open KEBall KEBall.Cegrell KEBall.BedfordTaylor
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocallyBoundedPshOn)

namespace CriticalMT

variable {n : ℕ} {Ω : Opens (ComplexModel n)} {r₀ : ℝ}
  {u : ComplexModel n → EReal} {v w : ComplexModel n → ℝ}

private theorem compactClosure (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 r₀) :
    IsCompact (closure (Ω : Set (ComplexModel n))) :=
  (isCompact_closedBall (0 : ComplexModel n) r₀).of_isClosed_subset isClosed_closure
    (closure_minimal (hΩ.trans ball_subset_closedBall) isClosed_closedBall)

private theorem truncated_nonpositive (hn : 0 < n)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 r₀) (hu : IsE1 Ω u)
    {c : ℝ} (hc : c ≤ 0) (x : ComplexModel n) (hx : x ∈ Ω) :
    truncatePotential u c x ≤ 0 := by
  obtain ⟨p⟩ := hu.2
  rw [← EReal.coe_le_coe_iff, coe_truncatePotential hu.1 c x hx, EReal.coe_zero]
  exact max_le ((p.le_term 0 x hx).trans (EReal.coe_le_coe_iff.mpr
    (nonpositive_bounded hn hΩ (p.term_mem 0) x hx))) (by exact_mod_cast hc)

/-- The uniform bounded energy of any defining sequence controls the
energy of every bounded truncation of its limit. -/
theorem domain_truncation_bound (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 r₀) {u : ComplexModel n → EReal}
    (hu : IsE1 Ω u) (p : E1Approximation Ω u)
    {c : ℝ} (hc : c < 0) :
    (∫⁻ x, ENNReal.ofReal (-truncatePotential u c x) ∂
      topMeasure (truncatePotential_locallyBoundedPsh hu c)) ≤ ⨆ j, boundedEnergy (p.term_mem j) := by
  let B := Ω
  let M := ⨆ j, boundedEnergy (p.term_mem j)
  let v := truncatePotential u c
  let vj (j : ℕ) (x : ComplexModel n) := max (p.term j x) c
  let hv := truncatePotential_locallyBoundedPsh hu c
  let hvjE (j : ℕ) := (p.term_mem j).truncate (compactClosure hΩ) hc
  let hvj (j : ℕ) := (hvjE j).locallyBoundedPsh
  let μ := topMeasure hv
  have hbound (χ : 𝓓(B, ℝ)) (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1) :
      (∫⁻ x, ENNReal.ofReal (χ x * -v x) ∂μ) ≤ M := by
    have ha (x : ComplexModel n) (hx : x ∈ B) : Antitone (fun j => vj j x) :=
      fun _ _ h => max_le_max_right _ (p.antitone x hx h)
    have hl (x : ComplexModel n) (hx : x ∈ B) : Tendsto (fun j => vj j x) atTop (𝓝 (v x)) :=
      p.tendsto_truncate hu.1 c x hx
    have hlim := (tendsto_weightedTopMeasure_of_decreasing hv hv hvj hvj ha ha hl hl χ).neg
    have hfin : M ≠ ⊤ := p.energyBound.ne
    have hle (j : ℕ) : -(∫ x, χ x * vj j x ∂topMeasure (hvj j)) ≤ M.toReal := by
      have he := boundedEnergy_truncate_le (compactClosure hΩ) (p.term_mem j) hc
      have htest : (∫⁻ x, ENNReal.ofReal (χ x * -vj j x) ∂topMeasure (hvj j)) ≤ boundedEnergy (hvjE j) := by
        apply lintegral_mono_ae
        have hdom : ∀ᵐ x ∂topMeasure (hvj j), x ∈ B := by
          rw [ae_iff]
          exact topMeasure_compl (hvj j)
        filter_upwards [hdom] with x hx
        exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left
          (neg_nonneg.mpr (nonpositive_bounded hn hΩ (hvjE j) x hx)) (hχ x).2)
      rw [lintegral_test_energy_eq_ofReal (hvj j) (nonpositive_bounded hn hΩ (hvjE j))
        χ (fun x => (hχ x).1)] at htest
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp
        (htest.trans (he.trans (le_iSup (fun j => boundedEnergy (p.term_mem j)) j)))
    have hleLim := le_of_tendsto hlim (Eventually.of_forall hle)
    rw [lintegral_test_energy_eq_ofReal hv (truncated_nonpositive hn hΩ hu hc.le) χ
      (fun x => (hχ x).1)]
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mpr hleLim
  exact lintegral_energy_le_of_cutoff_bound (topMeasure_compl hv) hbound

private def truncationLevel (k : ℕ) : ℝ := -((k : ℝ) + 1)

private theorem truncationLevel_neg (k : ℕ) : truncationLevel k < 0 := by
  unfold truncationLevel
  exact neg_lt_zero.mpr (by positivity)

private theorem truncationLevel_antitone : Antitone truncationLevel := by
  intro a b hab
  unfold truncationLevel
  exact neg_le_neg (by exact_mod_cast Nat.add_le_add_right hab 1)

private def superlevel (Ω : Opens (ComplexModel n)) (u : ComplexModel n → EReal) (k : ℕ) : Set (ComplexModel n) :=
  {x ∈ Ω | (truncationLevel k : EReal) < u x}

private theorem superlevel_mono (Ω : Opens (ComplexModel n)) (u : ComplexModel n → EReal) : Monotone (superlevel Ω u) := by
  intro k l hkl x hx
  exact ⟨hx.1, (EReal.coe_le_coe_iff.mpr (truncationLevel_antitone hkl)).trans_lt hx.2⟩

private theorem superlevel_eq_of_le (hu : IsE1 Ω u) {k l : ℕ} (hkl : k ≤ l) :
    {x ∈ Ω | truncationLevel k < truncatePotential u (truncationLevel l) x} =
      superlevel Ω u k := by
  ext x
  refine and_congr_right fun hx => ?_
  rw [← EReal.coe_lt_coe_iff, coe_truncatePotential hu.1 _ x hx, lt_max_iff]
  exact or_iff_left (not_lt_of_ge (EReal.coe_le_coe_iff.mpr (truncationLevel_antitone hkl)))

private theorem measurableSet_superlevel (hu : IsE1 Ω u) (k : ℕ) :
    MeasurableSet (superlevel Ω u k) := by
  rw [← superlevel_eq_of_le hu (le_refl k)]
  exact measurableSet_gt_on_domain (truncatePotential_locallyBoundedPsh hu (truncationLevel k)) _

private noncomputable def truncatedMeasure (hu : IsE1 Ω u) (k : ℕ) :
    Measure (ComplexModel n) :=
  topMeasure (truncatePotential_locallyBoundedPsh hu (truncationLevel k))

private theorem truncatedMeasure_restrict_eq (hu : IsE1 Ω u) {k l : ℕ} (hkl : k ≤ l) :
    (truncatedMeasure hu l).restrict (superlevel Ω u k) =
      (truncatedMeasure hu k).restrict (superlevel Ω u k) := by
  let hl := truncatePotential_locallyBoundedPsh hu (truncationLevel l)
  let hk := truncatePotential_locallyBoundedPsh hu (truncationLevel k)
  have hEq : EqOn (fun x => max (truncatePotential u (truncationLevel l) x) (truncationLevel k))
      (truncatePotential u (truncationLevel k)) (Ω : Set (ComplexModel n)) := by
    intro x hx
    apply EReal.coe_injective
    rw [max_coe_real, coe_truncatePotential hu.1 _ x hx, coe_truncatePotential hu.1 _ x hx,
      max_assoc, max_eq_right (EReal.coe_le_coe_iff.mpr (truncationLevel_antitone hkl))]
  have h := topMeasure_restrict_gt_truncation hl (truncationLevel k)
  change (truncatedMeasure hu l).restrict
      {x ∈ Ω | truncationLevel k < truncatePotential u (truncationLevel l) x} = _ at h
  rw [superlevel_eq_of_le hu hkl, topMeasure_congr (locallyBoundedPsh_max_const hl _) hk hEq] at h
  exact h

private noncomputable def restrictedTruncatedMeasure (hu : IsE1 Ω u) (k : ℕ) :
    Measure (ComplexModel n) :=
  (truncatedMeasure hu k).restrict (superlevel Ω u k)

private theorem restrictedTruncatedMeasure_mono (hu : IsE1 Ω u) :
    Monotone (restrictedTruncatedMeasure hu) := by
  intro k l hkl
  unfold restrictedTruncatedMeasure
  rw [← truncatedMeasure_restrict_eq hu hkl]
  exact Measure.restrict_mono (superlevel_mono Ω u hkl) le_rfl

/-- The finite-energy Monge–Ampère measure, constructed from the
compatible bounded truncations of the potential. -/
noncomputable def domainMA (hu : IsE1 Ω u) :
    Measure (ComplexModel n) :=
  increasingMeasureLimit (restrictedTruncatedMeasure hu) (restrictedTruncatedMeasure_mono hu)

private theorem domainMA_restrict_superlevel (hu : IsE1 Ω u) (k : ℕ) :
    (domainMA hu).restrict (superlevel Ω u k) = restrictedTruncatedMeasure hu k := by
  apply Measure.ext
  intro A hA
  let G := superlevel Ω u k
  have hG := measurableSet_superlevel hu k
  rw [Measure.restrict_apply hA, domainMA,
    increasingMeasureLimit_apply _ _ (hA.inter hG)]
  have hfixed {l : ℕ} (hkl : k ≤ l) :
      restrictedTruncatedMeasure hu l (A ∩ G) = restrictedTruncatedMeasure hu k A := by
    rw [restrictedTruncatedMeasure, Measure.restrict_apply (hA.inter hG),
      inter_assoc, inter_eq_left.mpr (superlevel_mono Ω u hkl),
      ← Measure.restrict_apply hA, truncatedMeasure_restrict_eq hu hkl]
    rfl
  apply le_antisymm
  · apply iSup_le
    intro l
    exact ((restrictedTruncatedMeasure_mono hu (le_max_left l k)) (A ∩ G)).trans_eq
      (hfixed (le_max_right l k))
  · exact (hfixed (le_refl k)).symm.le.trans (le_iSup (fun l => restrictedTruncatedMeasure hu l (A ∩ G)) k)

theorem domainMA_compl (hu : IsE1 Ω u) :
    domainMA hu (Ω : Set (ComplexModel n))ᶜ = 0 := by
  rw [domainMA, increasingMeasureLimit_apply _ _ Ω.isOpen.measurableSet.compl]
  apply le_antisymm (iSup_le ?_) bot_le
  intro k
  rw [restrictedTruncatedMeasure, Measure.restrict_apply Ω.isOpen.measurableSet.compl]
  have hempty : (Ω : Set (ComplexModel n))ᶜ ∩ superlevel Ω u k = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ hx => hx.1 hx.2.1
  rw [hempty, measure_empty]
  exact bot_le

/-- The nonnegative energy integral of a finite-energy potential. -/
noncomputable def integralEnergy (hu : IsE1 Ω u) : ℝ≥0∞ :=
  ∫⁻ x, (-u x).toENNReal ∂domainMA hu

theorem integralEnergy_le_iSup (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 r₀) (hu : IsE1 Ω u)
    (p : E1Approximation Ω u) :
    integralEnergy hu ≤ ⨆ j, boundedEnergy (p.term_mem j) := by
  rw [integralEnergy, domainMA, lintegral_increasingMeasureLimit]
  apply iSup_le
  intro k
  let c := truncationLevel k
  let g := truncatePotential u c
  have hEq (x : ComplexModel n) (hx : x ∈ superlevel Ω u k) :
      (-u x).toENNReal = ENNReal.ofReal (-g x) := by
    have h := coe_truncatePotential hu.1 c x hx.1
    rw [max_eq_left hx.2.le] at h
    rw [← h, ← EReal.coe_neg]
    rfl
  calc
    _ = ∫⁻ x, ENNReal.ofReal (-g x) ∂restrictedTruncatedMeasure hu k := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_superlevel hu k)] with x hx
      exact hEq x hx
    _ ≤ ∫⁻ x, ENNReal.ofReal (-g x) ∂truncatedMeasure hu k :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ _ := domain_truncation_bound hn hΩ hu p (truncationLevel_neg k)

theorem integralEnergy_lt_top (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 r₀) (hu : IsE1 Ω u) :
    integralEnergy hu < ⊤ := by
  obtain ⟨p⟩ := hu.2
  exact (integralEnergy_le_iSup hn hΩ hu p).trans_lt p.energyBound

theorem sublevel_mass_le {v : ComplexModel n → ℝ}
    (hv : IsLocallyBoundedPshOn Ω v)
    {A : Set (ComplexModel n)} (hA : MeasurableSet A) {r : ℝ} (hr : 0 < r)
    (hLevel : ∀ x ∈ A, x ∈ Ω → v x ≤ -r)
    {M : ℝ≥0∞} (hM : (∫⁻ x, ENNReal.ofReal (-v x) ∂topMeasure hv) ≤ M) :
    topMeasure hv A ≤ M / ENNReal.ofReal r := by
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hr)))
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm, ← Measure.restrict_apply_univ (μ := topMeasure hv) A, ← lintegral_const]
  refine (lintegral_mono_ae ?_).trans ((lintegral_mono' Measure.restrict_le_self le_rfl).trans hM)
  have hdom : ∀ᵐ x ∂topMeasure hv, x ∈ Ω := by
    rw [ae_iff]
    exact topMeasure_compl hv
  filter_upwards [ae_restrict_mem hA, ae_mono Measure.restrict_le_self hdom] with x hx hxB
  exact ENNReal.ofReal_le_ofReal (by linarith [hLevel x hx hxB])

private theorem truncatedMeasure_tail_le (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 r₀) (hu : IsE1 Ω u)
    (p : E1Approximation Ω u) {k l : ℕ} (hkl : k ≤ l) :
    truncatedMeasure hu l (superlevel Ω u k)ᶜ ≤
      (⨆ j, boundedEnergy (p.term_mem j)) / ENNReal.ofReal ((k : ℝ) + 1) := by
  apply sublevel_mass_le (truncatePotential_locallyBoundedPsh hu (truncationLevel l))
    (measurableSet_superlevel hu k).compl (by positivity) _
    (domain_truncation_bound hn hΩ hu p (truncationLevel_neg l))
  intro x hx hxB
  have hcut : u x ≤ (truncationLevel k : EReal) := le_of_not_gt fun h => hx ⟨hxB, h⟩
  change truncatePotential u (truncationLevel l) x ≤ truncationLevel k
  rw [← EReal.coe_le_coe_iff, coe_truncatePotential hu.1 _ x hxB]
  exact max_le hcut (EReal.coe_le_coe_iff.mpr (truncationLevel_antitone hkl))

private theorem domainMA_tail_le (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 r₀) (hu : IsE1 Ω u)
    (p : E1Approximation Ω u) (k : ℕ) :
    domainMA hu (superlevel Ω u k)ᶜ ≤
      (⨆ j, boundedEnergy (p.term_mem j)) / ENNReal.ofReal ((k : ℝ) + 1) := by
  rw [domainMA, increasingMeasureLimit_apply _ _ (measurableSet_superlevel hu k).compl]
  apply iSup_le
  intro l
  calc
    _ ≤ restrictedTruncatedMeasure hu (max l k) (superlevel Ω u k)ᶜ :=
      restrictedTruncatedMeasure_mono hu (le_max_left _ _) _
    _ ≤ truncatedMeasure hu (max l k) (superlevel Ω u k)ᶜ := Measure.restrict_le_self _
    _ ≤ _ := truncatedMeasure_tail_le hn hΩ hu p (le_max_right l k)

/-- The finite-energy measure is finite on compact subsets of the domain. -/
theorem domainMA_finite_on_compact (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 r₀) (hu : IsE1 Ω u)
    {K : Set (ComplexModel n)} (hK : IsCompact K) (hKB : K ⊆ Ω) :
    domainMA hu K < ⊤ := by
  obtain ⟨p⟩ := hu.2
  let G := superlevel Ω u 0
  let μ := domainMA hu
  let ν := truncatedMeasure hu 0
  have hG : MeasurableSet G := measurableSet_superlevel hu 0
  have hKG : μ (K ∩ G) ≤ ν K := by
    rw [← Measure.restrict_apply hK.measurableSet, domainMA_restrict_superlevel hu 0]
    exact Measure.restrict_le_self _
  have hTail : μ (K \ G) ≤ (⨆ j, boundedEnergy (p.term_mem j)) / ENNReal.ofReal (0 + 1) := by
    refine (measure_mono (fun _ hx => hx.2 : K \ G ⊆ Gᶜ)).trans ?_
    change domainMA hu (superlevel Ω u 0)ᶜ ≤ _
    simpa only [Nat.cast_zero] using domainMA_tail_le hn hΩ hu p 0
  rw [← measure_inter_add_sdiff (μ := μ) K hG]
  exact ENNReal.add_lt_top.mpr
    ⟨hKG.trans_lt (topMeasure_finite_on_compact _ hK hKB),
      hTail.trans_lt (ENNReal.div_lt_top p.energyBound.ne (by norm_num))⟩

private theorem integrable_of_compact_test {f : ComplexModel n → ℝ}
    (hfc : HasCompactSupport f) {μ : Measure (ComplexModel n)}
    (hf : AEMeasurable f μ) (hμ : μ (tsupport f) < ⊤)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ := by
  have hi : IntegrableOn f (tsupport f) μ :=
    Measure.integrableOn_of_bounded hμ.ne hf.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hC x)
  have h := hi.integrable_indicator hfc.isClosed.measurableSet
  rwa [indicator_eq_self.mpr (subset_tsupport f)] at h

private theorem abs_integral_sub_le_of_restrict_eq {f : ComplexModel n → ℝ}
    {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ x, |f x| ≤ C)
    {μ ν : Measure (ComplexModel n)} (hμ : Integrable f μ) (hν : Integrable f ν)
    {G : Set (ComplexModel n)} (hG : MeasurableSet G) (hEq : μ.restrict G = ν.restrict G)
    {R : ℝ≥0∞} (hR : R < ⊤) (hμR : μ Gᶜ ≤ R) (hνR : ν Gᶜ ≤ R) :
    dist (∫ x, f x ∂μ) (∫ x, f x ∂ν) ≤ 2 * C * R.toReal := by
  have hnorm (ρ : Measure (ComplexModel n)) (hρ : Integrable f ρ) (hρR : ρ Gᶜ ≤ R) :
      |∫ x in Gᶜ, f x ∂ρ| ≤ C * R.toReal := by
    have hFin : IsFiniteMeasure (ρ.restrict Gᶜ) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hρR.trans_lt hR⟩
    calc
      _ ≤ ∫ x in Gᶜ, |f x| ∂ρ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := ρ.restrict Gᶜ) f
      _ ≤ ∫ _ in Gᶜ, C ∂ρ := integral_mono hρ.restrict.abs (integrable_const C) hC
      _ = C * (ρ Gᶜ).toReal := by
        rw [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hR.ne hρR) hC₀
  rw [Real.dist_eq, ← integral_add_compl hG hμ, ← integral_add_compl hG hν, hEq,
    add_sub_add_left_eq_sub]
  have h := abs_add_le (∫ x in Gᶜ, f x ∂μ) (-(∫ x in Gᶜ, f x ∂ν))
  rw [← sub_eq_add_neg, abs_neg] at h
  exact h.trans (by linarith [hnorm μ hμ hμR, hnorm ν hν hνR])

private theorem truncation_error_bounded (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 r₀) (p : E1Approximation Ω u)
    {f : ComplexModel n → ℝ}
    (hf : ∀ μ : Measure (ComplexModel n), μ (Ω : Set (ComplexModel n))ᶜ = 0 →
      AEMeasurable f μ)
    (hfc : HasCompactSupport f) (hfB : tsupport f ⊆ Ω) {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ x, |f x| ≤ C)
    (j k : ℕ) :
    dist (∫ x, f x ∂topMeasure (p.term_mem j).locallyBoundedPsh)
      (∫ x, f x ∂topMeasure (locallyBoundedPsh_max_const (p.term_mem j).locallyBoundedPsh
        (truncationLevel k))) ≤
      2 * C * ((⨆ j, boundedEnergy (p.term_mem j)).toReal / ((k : ℝ) + 1)) := by
  let hu := p.term_mem j
  let c := truncationLevel k
  let hv := hu.truncate (compactClosure hΩ) (truncationLevel_neg k)
  let μ := topMeasure hu.locallyBoundedPsh
  let ν := topMeasure hv.locallyBoundedPsh
  let G := {x ∈ Ω | c < p.term j x}
  let M := ⨆ j, boundedEnergy (p.term_mem j)
  let R := M / ENNReal.ofReal ((k : ℝ) + 1)
  have hG := measurableSet_gt_on_domain hu.locallyBoundedPsh c
  have hEq : μ.restrict G = ν.restrict G := topMeasure_restrict_gt_truncation hu.locallyBoundedPsh c
  have hR : R < ⊤ := ENNReal.div_lt_top p.energyBound.ne (by positivity)
  have hLevel (x : ComplexModel n) (hx : x ∈ Gᶜ) (hxB : x ∈ Ω) :
      p.term j x ≤ c := le_of_not_gt fun h => hx ⟨hxB, h⟩
  have hμR : μ Gᶜ ≤ R :=
    sublevel_mass_le hu.locallyBoundedPsh hG.compl (by positivity) hLevel
      (le_iSup (fun j => boundedEnergy (p.term_mem j)) j)
  have hνR : ν Gᶜ ≤ R :=
    sublevel_mass_le hv.locallyBoundedPsh hG.compl (by positivity)
      (fun x hx hxB => max_le (hLevel x hx hxB) le_rfl)
      ((boundedEnergy_truncate_le (compactClosure hΩ) hu (truncationLevel_neg k)).trans
        (le_iSup (fun j => boundedEnergy (p.term_mem j)) j))
  have hμ := integrable_of_compact_test hfc (hf μ (topMeasure_compl hu.locallyBoundedPsh))
    (topMeasure_finite_on_compact hu.locallyBoundedPsh hfc hfB) hC
  have hν := integrable_of_compact_test hfc (hf ν (topMeasure_compl hv.locallyBoundedPsh))
    (topMeasure_finite_on_compact hv.locallyBoundedPsh hfc hfB) hC
  have h := abs_integral_sub_le_of_restrict_eq hC₀ hC hμ hν hG hEq hR hμR hνR
  have hreal : R.toReal = M.toReal / ((k : ℝ) + 1) := by
    simp only [R, ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity : 0 ≤ (k : ℝ) + 1)]
  rw [hreal] at h
  exact h

private theorem truncation_error_limit (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 r₀) (hu : IsE1 Ω u)
    (p : E1Approximation Ω u)
    {f : ComplexModel n → ℝ}
    (hf : ∀ μ : Measure (ComplexModel n), μ (Ω : Set (ComplexModel n))ᶜ = 0 →
      AEMeasurable f μ)
    (hfc : HasCompactSupport f) (hfB : tsupport f ⊆ Ω) {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ x, |f x| ≤ C)
    (k : ℕ) :
    dist (∫ x, f x ∂truncatedMeasure hu k) (∫ x, f x ∂domainMA hu) ≤
      2 * C * ((⨆ j, boundedEnergy (p.term_mem j)).toReal / ((k : ℝ) + 1)) := by
  let G := superlevel Ω u k
  let M := ⨆ j, boundedEnergy (p.term_mem j)
  let R := M / ENNReal.ofReal ((k : ℝ) + 1)
  have hR : R < ⊤ := ENNReal.div_lt_top p.energyBound.ne (by positivity)
  have ht := truncatePotential_locallyBoundedPsh hu (truncationLevel k)
  have hμ := integrable_of_compact_test hfc (hf (truncatedMeasure hu k) (topMeasure_compl ht))
    (topMeasure_finite_on_compact ht hfc hfB) hC
  have hν := integrable_of_compact_test hfc
    (hf (domainMA hu) (domainMA_compl hu))
    (domainMA_finite_on_compact hn hΩ hu hfc hfB) hC
  have h := abs_integral_sub_le_of_restrict_eq hC₀ hC hμ hν (measurableSet_superlevel hu k)
    (domainMA_restrict_superlevel hu k).symm hR
    (truncatedMeasure_tail_le hn hΩ hu p (le_refl k)) (domainMA_tail_le hn hΩ hu p k)
  have hreal : R.toReal = M.toReal / ((k : ℝ) + 1) := by
    simp only [R, ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity : 0 ≤ (k : ℝ) + 1)]
  rw [hreal] at h
  exact h

private theorem tendsto_domainMA_of_truncated_tests (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 r₀)
    (hu : IsE1 Ω u) (p : E1Approximation Ω u)
    {f : ComplexModel n → ℝ}
    (hf : ∀ μ : Measure (ComplexModel n), μ (Ω : Set (ComplexModel n))ᶜ = 0 →
      AEMeasurable f μ)
    (hfc : HasCompactSupport f) (hfB : tsupport f ⊆ Ω)
    {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ x, |f x| ≤ C)
    (htrunc : ∀ k : ℕ, Tendsto (fun j => ∫ x, f x ∂topMeasure
      (locallyBoundedPsh_max_const (p.term_mem j).locallyBoundedPsh (truncationLevel k))) atTop
      (𝓝 (∫ x, f x ∂truncatedMeasure hu k))) :
    Tendsto (fun j => ∫ x, f x ∂topMeasure (p.term_mem j).locallyBoundedPsh) atTop
      (𝓝 (∫ x, f x ∂domainMA hu)) := by
  let M := ⨆ j, boundedEnergy (p.term_mem j)
  let error (k : ℕ) := 2 * C * (M.toReal / ((k : ℝ) + 1))
  have hError : Tendsto error atTop (𝓝 0) := by
    have h := (tendsto_atTop_add_const_right atTop (1 : ℝ)
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop M.toReal
    simpa only [error, mul_zero] using h.const_mul (2 * C)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := (hError.eventually_lt_const (show 0 < ε / 3 by positivity)).exists
  let hq := fun j => locallyBoundedPsh_max_const (p.term_mem j).locallyBoundedPsh (truncationLevel k)
  have hWeak := htrunc k
  filter_upwards [Metric.tendsto_nhds.mp hWeak (ε / 3) (by positivity)] with j hj
  have hLeft : dist (∫ x, f x ∂topMeasure (p.term_mem j).locallyBoundedPsh)
      (∫ x, f x ∂topMeasure (hq j)) ≤ error k :=
    truncation_error_bounded hΩ p hf hfc hfB hC₀ hC j k
  have hRight : dist (∫ x, f x ∂truncatedMeasure hu k)
      (∫ x, f x ∂domainMA hu) ≤ error k :=
    truncation_error_limit hn hΩ hu p hf hfc hfB hC₀ hC k
  let a := ∫ x, f x ∂topMeasure (p.term_mem j).locallyBoundedPsh
  let b := ∫ x, f x ∂topMeasure (hq j)
  let c := ∫ x, f x ∂truncatedMeasure hu k
  let d := ∫ x, f x ∂domainMA hu
  change dist a d < ε
  change dist b c < ε / 3 at hj
  exact (dist_triangle4 a b c d).trans_lt (by linarith)

/-- Every defining sequence converges on compactly supported continuous
tests to the same finite-energy Monge–Ampère measure. -/
theorem tendsto_domainMA (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 r₀) (hu : IsE1 Ω u)
    (p : E1Approximation Ω u)
    {f : ComplexModel n → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfB : tsupport f ⊆ Ω) :
    Tendsto (fun j => ∫ x, f x ∂topMeasure (p.term_mem j).locallyBoundedPsh) atTop
      (𝓝 (∫ x, f x ∂domainMA hu)) := by
  obtain ⟨C₀, hC₀⟩ := (hfc.image_of_continuousOn hf.abs.continuousOn).bddAbove
  let C := max 0 C₀
  have hC (x : ComplexModel n) : |f x| ≤ C := by
    by_cases hx : x ∈ tsupport f
    · exact (hC₀ ⟨x, hx, rfl⟩).trans (le_max_right _ _)
    · simp only [image_eq_zero_of_notMem_tsupport hx, abs_zero, C, le_max_left]
  apply tendsto_domainMA_of_truncated_tests hn hΩ hu p
    (fun _ _ => hf.aemeasurable) hfc hfB (le_max_left _ _) hC
  intro k
  let q (j : ℕ) (x : ComplexModel n) := max (p.term j x) (truncationLevel k)
  let hq := fun j => locallyBoundedPsh_max_const (p.term_mem j).locallyBoundedPsh (truncationLevel k)
  let v := truncatePotential u (truncationLevel k)
  have hAnti (x : ComplexModel n) (hx : x ∈ Ω) : Antitone (fun j => q j x) :=
    fun _ _ h => max_le_max_right _ (p.antitone x hx h)
  have hLim (x : ComplexModel n) (hx : x ∈ Ω) :
      Tendsto (fun j => q j x) atTop (𝓝 (v x)) :=
    p.tendsto_truncate hu.1 (truncationLevel k) x hx
  exact tendsto_topMeasure_of_decreasing
    (truncatePotential_locallyBoundedPsh hu (truncationLevel k)) hq hAnti hLim f hf hfc hfB

private theorem weightedTest_aemeasurable {v : ComplexModel n → ℝ}
    (hv : IsLocallyBoundedPshOn Ω v) (χ : 𝓓(Ω, ℝ))
    (μ : Measure (ComplexModel n)) (hμ : μ (Ω : Set (ComplexModel n))ᶜ = 0) :
    AEMeasurable (fun x => χ x * v x) μ := by
  have hdom : ∀ᵐ x ∂μ, x ∈ Ω := by rwa [ae_iff]
  have hvmeas := aemeasurable_restrict_of_measurable_subtype
    Ω.isOpen.measurableSet (measurable_subtype_of_locallyBoundedPsh hv)
    (μ := μ)
  rw [Measure.restrict_eq_self_of_ae_mem hdom] at hvmeas
  exact χ.continuous.aemeasurable.mul hvmeas

private theorem weightedTest_bdd {v : ComplexModel n → ℝ}
    (hv : IsLocallyBoundedPshOn Ω v) (χ : 𝓓(Ω, ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |χ x * v x| ≤ C := by
  obtain ⟨D, hD⟩ := (χ.hasCompactSupport.image_of_continuousOn χ.continuous.abs.continuousOn).bddAbove
  obtain ⟨B, hB₀, hB⟩ := hv.exists_compact_abs_bound χ.hasCompactSupport χ.tsupport_subset
  let C := max 0 D * B
  refine ⟨C, mul_nonneg (le_max_left _ _) hB₀, fun x => ?_⟩
  by_cases hx : x ∈ tsupport χ
  · rw [abs_mul]
    exact mul_le_mul ((hD ⟨x, hx, rfl⟩).trans (le_max_right _ _)) (hB x hx)
      (abs_nonneg _) (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport (f := χ) hx, zero_mul, abs_zero]
    exact mul_nonneg (le_max_left _ _) hB₀

theorem integrable_test_mul_domainMA (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 r₀) (hu : IsE1 Ω u)
    {v : ComplexModel n → ℝ} (hv : IsLocallyBoundedPshOn Ω v)
    (χ : 𝓓(Ω, ℝ)) :
    Integrable (fun x => χ x * v x) (domainMA hu) := by
  obtain ⟨C, _, hC⟩ := weightedTest_bdd hv χ
  have hs : tsupport (fun x => χ x * v x) ⊆ tsupport χ := tsupport_mul_subset_left
  exact integrable_of_compact_test χ.hasCompactSupport.mul_right
    (weightedTest_aemeasurable hv χ _ (domainMA_compl hu))
    (domainMA_finite_on_compact hn hΩ hu χ.hasCompactSupport χ.tsupport_subset
      |>.trans_le' (measure_mono hs)) hC

/-- Compactly supported PSH weights are also valid tests for convergence
along the defining Cegrell approximation. -/
theorem tendsto_weighted_domainMA (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 r₀) (hu : IsE1 Ω u)
    (p : E1Approximation Ω u)
    {v : ComplexModel n → ℝ} (hv : IsLocallyBoundedPshOn Ω v)
    (χ : 𝓓(Ω, ℝ)) :
    Tendsto (fun j => ∫ x, χ x * v x ∂topMeasure (p.term_mem j).locallyBoundedPsh) atTop
      (𝓝 (∫ x, χ x * v x ∂domainMA hu)) := by
  obtain ⟨C, hC₀, hC⟩ := weightedTest_bdd hv χ
  have hs : tsupport (fun x => χ x * v x) ⊆ tsupport χ := tsupport_mul_subset_left
  apply tendsto_domainMA_of_truncated_tests hn hΩ hu p
    (weightedTest_aemeasurable hv χ) χ.hasCompactSupport.mul_right (hs.trans χ.tsupport_subset) hC₀ hC
  intro k
  let q (j : ℕ) (x : ComplexModel n) := max (p.term j x) (truncationLevel k)
  let hq := fun j => locallyBoundedPsh_max_const (p.term_mem j).locallyBoundedPsh (truncationLevel k)
  let v := truncatePotential u (truncationLevel k)
  have hAnti (x : ComplexModel n) (hx : x ∈ Ω) : Antitone (fun j => q j x) :=
    fun _ _ h => max_le_max_right _ (p.antitone x hx h)
  have hLim (x : ComplexModel n) (hx : x ∈ Ω) :
      Tendsto (fun j => q j x) atTop (𝓝 (v x)) :=
    p.tendsto_truncate hu.1 (truncationLevel k) x hx
  exact tendsto_weightedTopMeasure_of_decreasing hv
    (truncatePotential_locallyBoundedPsh hu (truncationLevel k)) (fun _ => hv) hq
    (fun _ _ => antitone_const) hAnti (fun _ _ => tendsto_const_nhds) hLim χ

/-- On the bounded class the finite-energy measure is the original
Bedford–Taylor measure. -/
theorem domainMA_eq_topMeasure (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 r₀)
    {v : ComplexModel n → ℝ} (hv : IsE0 Ω v) :
    domainMA hv.isE1 = topMeasure hv.locallyBoundedPsh := by
  apply ambientMeasure_eq_of_smooth_test (domainMA_compl hv.isE1)
    (topMeasure_compl hv.locallyBoundedPsh)
    (fun _ => domainMA_finite_on_compact hn hΩ hv.isE1)
    (fun _ => topMeasure_finite_on_compact hv.locallyBoundedPsh)
  intro φ
  let p : E1Approximation Ω (fun x => (v x : EReal)) :=
    ⟨fun _ => v, fun _ => hv, fun _ _ _ _ _ => le_rfl, fun _ _ => tendsto_const_nhds,
      by simpa only [ciSup_const] using boundedEnergy_lt_top hv⟩
  exact tendsto_nhds_unique (tendsto_domainMA hn hΩ hv.isE1 p
    φ.continuous φ.hasCompactSupport φ.tsupport_subset) tendsto_const_nhds

theorem integralEnergy_eq_boundedEnergy (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 r₀)
    {v : ComplexModel n → ℝ} (hv : IsE0 Ω v) :
    integralEnergy hv.isE1 = boundedEnergy hv := by
  rw [integralEnergy, boundedEnergy, domainMA_eq_topMeasure hn hΩ hv]
  apply lintegral_congr
  intro x
  rw [← EReal.coe_neg]
  rfl

/-- An upper potential has energy bounded by its integral against the
top measure of the lower potential. -/
theorem domain_cross_le (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 r₀) {u v : ComplexModel n → ℝ}
    (hu : IsE0 Ω u) (hv : IsE0 Ω v)
    (hle : ∀ x ∈ Ω, u x ≤ v x) :
    boundedEnergy hv ≤ crossEnergy hu v := by
  let B := Ω
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have hεAnti : Antitone ε := fun i j hij => one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hεLim : Tendsto ε atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ)
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop 1
  let q (j : ℕ) (x : ComplexModel n) := max (u x) (v x + -ε j)
  have hq (j : ℕ) : IsE0 B (q j) ∧
      ∃ K : Set (ComplexModel n), IsCompact K ∧ K ⊆ B ∧ EqOn u (q j) (B \ K) :=
    hu.max_shift (compactClosure hΩ) hv.locallyBoundedPsh
      (nonpositive_bounded hn hΩ hu) (nonpositive_bounded hn hΩ hv) (hε j)
  let hqE (j : ℕ) := (hq j).1
  have hqBound (j : ℕ) :
      (∫ x, q j x ∂topMeasure hu.locallyBoundedPsh) ≤
        ∫ x, q j x ∂topMeasure (hqE j).locallyBoundedPsh := by
    obtain ⟨K, hK, hKB, he⟩ := (hq j).2
    exact compact_comparison hu (hqE j) (fun x _ => le_max_left _ _) hK hKB he
  let p (j : ℕ) (x : ComplexModel n) := q j x + ε j
  let hp (j : ℕ) := locallyBoundedPsh_add_const (hqE j).locallyBoundedPsh (ε j)
  have hEq (j : ℕ) (x : ComplexModel n) : p j x = max (u x + ε j) (v x) := by
    change max (u x) (v x + -ε j) + ε j = _
    rw [← max_add_add_right]
    simp only [neg_add_cancel_right]
  have hAnti (x : ComplexModel n) (_ : x ∈ B) : Antitone (fun j => p j x) := by
    intro i j hij
    change p j x ≤ p i x
    rw [hEq, hEq]
    exact max_le_max_right _ (add_le_add le_rfl (hεAnti hij))
  have hLim (x : ComplexModel n) (hx : x ∈ B) :
      Tendsto (fun j => p j x) atTop (𝓝 (v x)) := by
    simp_rw [hEq]
    simpa only [add_zero, max_eq_right (hle x hx)] using
      ((tendsto_const_nhds (x := u x)).add hεLim).max (tendsto_const_nhds (x := v x))
  apply lintegral_energy_le_of_cutoff_bound (topMeasure_compl hv.locallyBoundedPsh)
  intro χ hχ
  have hχnonneg (x : ComplexModel n) : 0 ≤ χ x := (hχ x).1
  have hlim := (tendsto_weightedTopMeasure_of_decreasing hv.locallyBoundedPsh
    hv.locallyBoundedPsh hp hp hAnti hAnti hLim hLim χ).neg
  let μ := topMeasure hu.locallyBoundedPsh
  let : IsFiniteMeasure μ := ⟨hu.finiteMass⟩
  let L := -(∫ x, v x ∂μ)
  have hbound (j : ℕ) :
      -(∫ x, χ x * p j x ∂topMeasure (hp j)) ≤ L + ε j * μ.real univ := by
    let ν := topMeasure (hqE j).locallyBoundedPsh
    have hν : ∀ᵐ x ∂ν, x ∈ B := by
      rw [ae_iff]
      exact topMeasure_compl (hqE j).locallyBoundedPsh
    have htest : (∫ x, q j x ∂ν) ≤ ∫ x, χ x * p j x ∂ν :=
      integral_mono_ae ((hqE j).integrable_against_topMeasure (hqE j))
        (integrable_test_mul_topMeasure (hp j) (hqE j).locallyBoundedPsh χ) (by
          filter_upwards [hν] with x hx
          calc
            q j x ≤ χ x * q j x :=
              le_mul_of_le_one_left (nonpositive_bounded hn hΩ (hqE j) x hx) (hχ x).2
            _ ≤ χ x * p j x :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hε j).le) (hχnonneg x))
    have herr : (∫ x, v x ∂μ) - ε j * μ.real univ ≤ ∫ x, q j x ∂μ := by
      have hi := integral_mono
        ((hv.integrable_against_topMeasure hu).sub (integrable_const (ε j)))
        ((hqE j).integrable_against_topMeasure hu)
        (fun x => show v x - ε j ≤ q j x from by rw [sub_eq_add_neg]; exact le_max_right _ _)
      change (∫ x, v x - ε j ∂μ) ≤ ∫ x, q j x ∂μ at hi
      rw [integral_sub (hv.integrable_against_topMeasure hu) (integrable_const (ε j)),
        integral_const, smul_eq_mul, mul_comm] at hi
      exact hi
    rw [show topMeasure (hp j) = ν from topMeasure_add_const (hqE j).locallyBoundedPsh _]
    have horder := herr.trans ((hqBound j).trans htest)
    dsimp only [L]
    linarith
  have hRhs : Tendsto (fun j => L + ε j * μ.real univ) atTop (𝓝 L) := by
    simpa only [zero_mul, add_zero] using (tendsto_const_nhds (x := L)).add
      (hεLim.mul_const (μ.real univ))
  rw [lintegral_test_energy_eq_ofReal hv.locallyBoundedPsh (nonpositive_bounded hn hΩ hv) χ hχnonneg,
    crossEnergy_eq_ofReal hu hv (nonpositive_bounded hn hΩ hv)]
  exact ENNReal.ofReal_le_ofReal (le_of_tendsto_of_tendsto' hlim hRhs hbound)

private theorem cutoff_tail_le (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 r₀)
    (hv : IsE0 Ω v) (hw : IsE0 Ω w)
    {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε)
    (χ : 𝓓(Ω, ℝ)) (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hχ₁ : ∀ x ∈ Ω, v x ≤ -ε → χ x = 1) :
    (∫⁻ x, ENNReal.ofReal ((1 - χ x) * -v x) ∂topMeasure hw.locallyBoundedPsh) ≤
      ENNReal.ofReal ε *
        (topMeasure (hv.const_mul ha).locallyBoundedPsh) univ +
        boundedEnergy hw / ENNReal.ofReal a := by
  let B := Ω
  let A : Set (ComplexModel n) := {x ∈ B | a * v x < w x}
  let μ := topMeasure hw.locallyBoundedPsh
  let ρ := topMeasure (hv.const_mul ha).locallyBoundedPsh
  have hA : MeasurableSet A :=
    measurableSet_lt_of_locallyBoundedPsh (hv.const_mul ha).locallyBoundedPsh hw.locallyBoundedPsh
  have hdom : ∀ᵐ x ∂μ, x ∈ B := by
    rw [ae_iff]
    exact topMeasure_compl hw.locallyBoundedPsh
  have hcomp : μ A ≤ ρ A := (hv.const_mul ha).compare (compactClosure hΩ)
    hw.locallyBoundedPsh (nonpositive_bounded hn hΩ hw)
  have hin (x : ComplexModel n) (hx : x ∈ B) : (1 - χ x) * -v x ≤ ε := by
    by_cases h : v x ≤ -ε
    · rw [hχ₁ x hx h, sub_self, zero_mul]
      exact hε.le
    · have hneg := neg_nonneg.mpr (nonpositive_bounded hn hΩ hv x hx)
      exact (mul_le_of_le_one_left hneg (sub_le_self _ (hχ x).1)).trans
        (by linarith [lt_of_not_ge h])
  have hfirst : (∫⁻ x in A, ENNReal.ofReal ((1 - χ x) * -v x) ∂μ) ≤
      ENNReal.ofReal ε * ρ univ := by
    calc
      _ ≤ ∫⁻ _ in A, ENNReal.ofReal ε ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_mono Measure.restrict_le_self hdom] with x hx
        exact ENNReal.ofReal_le_ofReal (hin x hx)
      _ = ENNReal.ofReal ε * μ A := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ _ := mul_le_mul_right (hcomp.trans (measure_mono (subset_univ _))) _
  have hsecond : (∫⁻ x in Aᶜ, ENNReal.ofReal ((1 - χ x) * -v x) ∂μ) ≤
      boundedEnergy hw / ENNReal.ofReal a := by
    calc
      _ ≤ ∫⁻ x in Aᶜ, ENNReal.ofReal (-w x) * (ENNReal.ofReal a)⁻¹ ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hA.compl, ae_mono Measure.restrict_le_self hdom] with x hxA hxB
        have hx : w x ≤ a * v x := le_of_not_gt fun h => hxA ⟨hxB, h⟩
        rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos ha]
        apply ENNReal.ofReal_le_ofReal
        apply (mul_le_of_le_one_left (neg_nonneg.mpr (nonpositive_bounded hn hΩ hv x hxB))
          (sub_le_self _ (hχ x).1)).trans
        exact (le_div_iff₀ ha).mpr (by linarith)
      _ ≤ ∫⁻ x, ENNReal.ofReal (-w x) * (ENNReal.ofReal a)⁻¹ ∂μ :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := by
        rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (by positivity)), ← div_eq_mul_inv]
        rfl
  rw [← lintegral_add_compl _ hA]
  exact add_le_add hfirst hsecond

private theorem crossEnergy_eq_cutoff_add_tail (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 r₀)
    (hv : IsE0 Ω v) (hw : IsE0 Ω w)
    (χ : 𝓓(Ω, ℝ)) (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1) :
    crossEnergy hw v =
      (∫⁻ x, ENNReal.ofReal (χ x * -v x) ∂topMeasure hw.locallyBoundedPsh) +
      (∫⁻ x, ENNReal.ofReal ((1 - χ x) * -v x) ∂topMeasure hw.locallyBoundedPsh) := by
  let μ := topMeasure hw.locallyBoundedPsh
  have hdom : ∀ᵐ x ∂μ, x ∈ Ω := by
    rw [ae_iff]
    exact topMeasure_compl hw.locallyBoundedPsh
  have hmeas : AEMeasurable (fun x => ENNReal.ofReal (χ x * -v x)) μ := by
    simpa only [Pi.neg_apply, mul_neg] using
      (integrable_test_mul_topMeasure hv.locallyBoundedPsh hw.locallyBoundedPsh χ).neg.aemeasurable.ennreal_ofReal
  rw [← lintegral_add_left' hmeas]
  apply lintegral_congr_ae
  filter_upwards [hdom] with x hx
  have hneg := neg_nonneg.mpr (nonpositive_bounded hn hΩ hv x hx)
  rw [← ENNReal.ofReal_add (mul_nonneg (hχ x).1 hneg) (mul_nonneg (sub_nonneg.mpr (hχ x).2) hneg)]
  congr 1
  ring

private theorem tendsto_cutoff_crossEnergy (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 r₀) (hu : IsE1 Ω u)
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

/-- The integral energy is the supremum of the bounded energies of
any defining decreasing sequence. -/
theorem integralEnergy_eq_iSup (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 r₀) (hu : IsE1 Ω u)
    (p : E1Approximation Ω u) :
    integralEnergy hu = ⨆ j, boundedEnergy (p.term_mem j) := by
  refine le_antisymm (integralEnergy_le_iSup hn hΩ hu p) (iSup_le fun i => ?_)
  let B := Ω
  let v := p.term i
  let hv := p.term_mem i
  let M := ⨆ j, boundedEnergy (p.term_mem j)
  let L := integralEnergy hu
  have hb (a : ℝ) (ha : 0 < a) (ε : ℝ) (hε : 0 < ε) :
      boundedEnergy hv ≤ L +
        (ENNReal.ofReal ε * topMeasure (hv.const_mul ha).locallyBoundedPsh univ +
          M / ENNReal.ofReal a) := by
    let K := closure {x ∈ B | v x ≤ -ε}
    have hKB : K ⊆ B := sublevel_closure_subset hv (neg_lt_zero.mpr hε)
    have hK : IsCompact K := (compactClosure hΩ).of_isClosed_subset
      isClosed_closure (closure_mono fun _ hx => hx.1)
    obtain ⟨χ, hχ, hχK⟩ := exists_testFunction_one_on hK hKB
    have hχ₁ (x : ComplexModel n) (hx : x ∈ B) (hle : v x ≤ -ε) : χ x = 1 :=
      hχK (subset_closure ⟨hx, hle⟩)
    let T (j : ℕ) := ∫⁻ x, ENNReal.ofReal (χ x * -v x) ∂topMeasure (p.term_mem j).locallyBoundedPsh
    let Tlim := ∫⁻ x, ENNReal.ofReal (χ x * -v x) ∂domainMA hu
    let R := ENNReal.ofReal ε * topMeasure (hv.const_mul ha).locallyBoundedPsh univ +
      M / ENNReal.ofReal a
    have hT : Tendsto T atTop (𝓝 Tlim) :=
      tendsto_cutoff_crossEnergy hn hΩ hu p hv χ fun x => (hχ x).1
    have hle : ∀ᶠ j in atTop, boundedEnergy hv ≤ T j + R := by
      filter_upwards [eventually_ge_atTop i] with j hj
      have hE := domain_cross_le hn hΩ (p.term_mem j) hv
        (fun x hx => p.antitone x hx hj)
      rw [crossEnergy_eq_cutoff_add_tail hn hΩ hv (p.term_mem j) χ hχ] at hE
      have hratio : boundedEnergy (p.term_mem j) / ENNReal.ofReal a ≤
          M / ENNReal.ofReal a :=
        ENNReal.div_le_div_right (le_iSup (fun j => boundedEnergy (p.term_mem j)) j) _
      exact hE.trans (add_le_add le_rfl
        ((cutoff_tail_le hn hΩ hv (p.term_mem j) ha hε χ hχ hχ₁).trans (add_le_add le_rfl hratio)))
    have hlim : boundedEnergy hv ≤ Tlim + R :=
      le_of_tendsto_of_tendsto tendsto_const_nhds (hT.add tendsto_const_nhds) hle
    have hTL : Tlim ≤ L := by
      apply lintegral_mono_ae
      have hdom : ∀ᵐ x ∂domainMA hu, x ∈ B := by
        rw [ae_iff]
        exact domainMA_compl hu
      filter_upwards [hdom] with x hx
      calc
        _ ≤ ENNReal.ofReal (-v x) := ENNReal.ofReal_le_ofReal
          (mul_le_of_le_one_left (neg_nonneg.mpr (nonpositive_bounded hn hΩ hv x hx)) (hχ x).2)
        _ = (-((v x : ℝ) : EReal)).toENNReal := by rw [← EReal.coe_neg]; rfl
        _ ≤ _ := EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (p.le_term i x hx))
    exact hlim.trans (add_le_add hTL le_rfl)
  have hsmall (a : ℝ) (ha : 0 < a) : boundedEnergy hv ≤ L + M / ENNReal.ofReal a := by
    let C := topMeasure (hv.const_mul ha).locallyBoundedPsh univ
    have hC := (hv.const_mul ha).finiteMass.ne
    let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
    have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
    have hεlim : Tendsto ε atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right atTop (1 : ℝ)
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop 1
    have hProd : Tendsto (fun j => ENNReal.ofReal (ε j) * C) atTop (𝓝 0) := by
      have he (j : ℕ) : ENNReal.ofReal (ε j * C.toReal) = ENNReal.ofReal (ε j) * C := by
        rw [ENNReal.ofReal_mul (hε j).le, ENNReal.ofReal_toReal hC]
      simpa only [zero_mul, ENNReal.ofReal_zero] using
        (ENNReal.tendsto_ofReal (hεlim.mul_const C.toReal)).congr he
    have hlim : Tendsto (fun j => L + (ENNReal.ofReal (ε j) * C + M / ENNReal.ofReal a))
        atTop (𝓝 (L + M / ENNReal.ofReal a)) := by
      simpa only [zero_add] using (tendsto_const_nhds (x := L)).add
        (hProd.add (tendsto_const_nhds (x := M / ENNReal.ofReal a)))
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun j => hb a ha (ε j) (hε j)
  let a (j : ℕ) : ℝ := (j : ℝ) + 1
  have ha (j : ℕ) : 0 < a j := by dsimp [a]; positivity
  have hRatio : Tendsto (fun j => M / ENNReal.ofReal (a j)) atTop (𝓝 0) := by
    have h := (tendsto_atTop_add_const_right atTop (1 : ℝ)
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop M.toReal
    have hEq (j : ℕ) : ENNReal.ofReal (M.toReal / a j) = M / ENNReal.ofReal (a j) := by
      rw [ENNReal.ofReal_div_of_pos (ha j), ENNReal.ofReal_toReal p.energyBound.ne]
    simpa only [ENNReal.ofReal_zero] using (ENNReal.tendsto_ofReal h).congr hEq
  have hlim : Tendsto (fun j => L + M / ENNReal.ofReal (a j)) atTop (𝓝 L) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := L)).add hRatio
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun j => hsmall (a j) (ha j)

/-- The energy defined through bounded majorants has an integral representation
even when the potential takes the value negative infinity. -/
theorem domainEnergy_eq_integral (hn : 0 < n)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 r₀) (hu : IsE1 Ω u) :
    domainEnergy Ω u = ∫⁻ x, (-u x).toENNReal ∂domainMA hu := by
  obtain ⟨p⟩ := hu.2
  exact (domainEnergy_eq_iSup hn hΩ p).trans (integralEnergy_eq_iSup hn hΩ hu p).symm

/-- The local definition agrees with KE-ball on its entire finite-energy class. -/
theorem domainMA_ball (hu : IsE1 (complexUnitBall n) u) :
    domainMA hu = mongeAmpereMeasure hu := by
  rfl

/-- The singular measure gives no mass to the pole set. -/
theorem domainMA_ae_finite (hu : IsE1 Ω u) :
    ∀ᵐ x ∂domainMA hu, u x ≠ ⊥ := by
  rw [ae_iff]
  let P := ⋂ k : ℕ, (superlevel Ω u k)ᶜ
  have hP : MeasurableSet P :=
    MeasurableSet.iInter fun k => (measurableSet_superlevel hu k).compl
  have hsub : {x | ¬ u x ≠ ⊥} ⊆ P := by
    intro x hx
    have he : u x = ⊥ := not_not.mp hx
    exact mem_iInter.mpr fun k h =>
      not_lt_of_ge (show u x ≤ (truncationLevel k : EReal) by rw [he]; exact bot_le) h.2
  apply measure_mono_null hsub
  rw [domainMA, increasingMeasureLimit_apply _ _ hP]
  apply le_antisymm (iSup_le ?_) bot_le
  intro k
  have hempty : P ∩ superlevel Ω u k = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (show x ∉ superlevel Ω u k from mem_iInter.mp hx.1 k) hx.2
  rw [restrictedTruncatedMeasure, Measure.restrict_apply hP, hempty, measure_empty]
  exact bot_le

/-- Integrability with respect to the singular Monge–Ampère measure itself,
and equality with the ordinary real-valued energy integral. -/
theorem domainEnergy_real (hn : 0 < n)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 r₀) (hu : IsE1 Ω u) :
    Integrable (fun x => -(u x).toReal) (domainMA hu) ∧
    (domainEnergy Ω u).toReal = ∫ x, -(u x).toReal ∂domainMA hu := by
  obtain ⟨p⟩ := hu.2
  have hdom : ∀ᵐ x ∂domainMA hu, x ∈ Ω := by
    rw [ae_iff]
    exact domainMA_compl hu
  have hm : AEMeasurable (fun x => -(u x).toReal) (domainMA hu) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hdom]
    apply aemeasurable_restrict_of_measurable_subtype Ω.isOpen.measurableSet
    exact (measurable_ereal_toReal.comp
      (upperSemicontinuousOn_iff_restrict.mpr hu.1.upperSemicontinuousOn).measurable).neg
  have hpos : 0 ≤ᵐ[domainMA hu] fun x => -(u x).toReal := by
    filter_upwards [hdom, domainMA_ae_finite hu] with x hx hb
    change 0 ≤ -(u x).toReal
    rw [neg_nonneg, ← EReal.coe_le_coe_iff, EReal.coe_toReal (hu.1 x hx).ne_top hb]
    exact (p.le_term 0 x hx).trans (EReal.coe_le_coe_iff.mpr
      (nonpositive_bounded hn hΩ (p.term_mem 0) x hx))
  have hlin : (∫⁻ x, ENNReal.ofReal (-(u x).toReal) ∂domainMA hu) = integralEnergy hu := by
    apply lintegral_congr_ae
    filter_upwards [hdom, domainMA_ae_finite hu] with x hx hb
    rw [← EReal.real_coe_toENNReal, EReal.coe_neg, EReal.coe_toReal (hu.1 x hx).ne_top hb]
  have hi : Integrable (fun x => -(u x).toReal) (domainMA hu) :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hpos).mpr
      (hlin.trans_lt (integralEnergy_lt_top hn hΩ hu))⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hpos] at hlin
  rw [domainEnergy_eq_integral hn hΩ hu]
  change (integralEnergy hu).toReal = _
  rw [← hlin, ENNReal.toReal_ofReal (integral_nonneg_of_ae hpos)]

/-- Critical Moser–Trudinger with the integral energy, without any
assumption identifying that integral with a limit of smooth energies. -/
theorem critical_domain_integral (hn : 0 < n) (hR : 0 < r₀)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 r₀) (hu : IsE1 Ω u)
    (hne : ∃ x ∈ Ω, u x ≠ 0) :
    let f := fun z => Real.exp (paperAlpha n *
      |(u z).toReal / paperNorm n (∫⁻ x, (-u x).toENNReal ∂domainMA hu)| ^ (((n:ℝ) + 1) / n))
    IntegrableOn f Ω volume ∧
      (∫ z in (Ω : Set (ComplexModel n)), f z ∂volume) ≤
        volume.real (ball (0 : ComplexModel n) r₀) *
          (criticalConstant n * Real.exp (MoserTrudinger.harmonicConstant n)) := by
  rw [← domainEnergy_eq_integral hn hΩ hu]
  exact critical_domain_real hn hR hΩ hu hne

end CriticalMT
