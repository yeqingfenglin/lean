import CriticalMT

/-!
# The finite-energy endpoint on bounded open sets

On any bounded open set, `domainEnergy` is defined by bounded E₀
majorants and equals the supremum of energies along *every* defining
decreasing approximation. On the ball this agrees with the integral
energy from KE-ball.

Theorem `critical_domain_energy` gives the Euclidean estimate in the
normalization of the manuscript. The integrand takes the value infinity
at a pole. Monotone convergence applies before discarding any exceptional
set.
-/

set_option autoImplicit false

open Filter MeasureTheory Metric Set TopologicalSpace
open KEBall KEBall.Cegrell KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
open scoped ENNReal Topology

noncomputable section
namespace CriticalMT

variable {n : ℕ} {Ω : Opens (ComplexModel n)} {R : ℝ}
  {v : ComplexModel n → EReal} {a : ℝ}

/-- Extended power exponential. In particular a negative infinite potential
is never silently replaced by the real number zero. -/
def domainWeight (n : ℕ) (a : ℝ) (w : EReal) : ℝ≥0∞ :=
  EReal.exp ((a : EReal) * (((-w).toENNReal ^ (((n:ℝ) + 1) / n) : ℝ≥0∞) : EReal))

theorem domainWeight_bot (hn : 0 < n) (ha : 0 < a) : domainWeight n a ⊥ = ∞ := by
  have hq : 0 < ((n : ℝ) + 1) / n := by positivity
  simp [domainWeight, ENNReal.top_rpow_of_pos hq, EReal.coe_mul_top_of_pos ha]

theorem domainWeight_coe (n : ℕ) (a : ℝ) {x : ℝ} (hx : x ≤ 0) :
    domainWeight n a (x : EReal) =
      ENNReal.ofReal (Real.exp (a * |x| ^ (((n:ℝ) + 1) / n))) := by
  have hq : 0 ≤ ((n:ℝ) + 1) / n := by positivity
  have hp := Real.rpow_nonneg (neg_nonneg.mpr hx) (((n:ℝ) + 1) / n)
  rw [domainWeight, abs_of_nonpos hx, ← EReal.coe_neg, EReal.real_coe_toENNReal,
    ENNReal.ofReal_rpow_of_nonneg (neg_nonneg.mpr hx) hq, EReal.coe_ennreal_ofReal,
    max_eq_left (by exact_mod_cast hp), ← EReal.coe_mul, EReal.exp_coe]

theorem continuous_domainWeight (n : ℕ) (a : ℝ) : Continuous (domainWeight n a) := by
  have h : Continuous (fun w : EReal =>
      (((-w).toENNReal ^ (((n:ℝ) + 1) / n) : ℝ≥0∞) : EReal)) :=
    continuous_coe_ennreal_ereal.comp
      (ENNReal.continuous_rpow_const.comp (EReal.continuous_toENNReal.comp continuous_neg))
  apply continuous_iff_continuousAt.mpr
  intro w
  exact (ENNReal.continuous_exp.tendsto _).comp (EReal.Tendsto.const_mul (h.tendsto w)
    (Or.inl (EReal.coe_ne_bot a)) (Or.inl (EReal.coe_ne_top a)))

/-- Monotone convergence of the Euclidean power exponential, proved for
any nonnegative coefficient, with no integrability assumption on the limit. -/
theorem tendsto_domain_weights (hn : 0 < n)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (p : E1Approximation Ω v) (ha : 0 ≤ a) :
    Tendsto (fun j => ∫⁻ z in (Ω : Set (ComplexModel n)),
      ENNReal.ofReal (Real.exp (a * |p.term j z| ^ (((n:ℝ) + 1) / n))) ∂volume)
      atTop (𝓝 (∫⁻ z in (Ω : Set (ComplexModel n)), domainWeight n a (v z) ∂volume)) := by
  let F (j : ℕ) (z : ComplexModel n) := domainWeight n a (p.term j z : EReal)
  have h0 (j : ℕ) (z : ComplexModel n) (hz : z ∈ Ω) :=
    nonpositive_bounded hn hΩ (p.term_mem j) z hz
  have hf (j : ℕ) : AEMeasurable (F j) (volume.restrict (Ω : Set (ComplexModel n))) := by
    apply aemeasurable_restrict_of_measurable_subtype Ω.isOpen.measurableSet
    have hm : Measurable (fun z : Ω => (p.term j z : EReal)) :=
      (upperSemicontinuousOn_iff_restrict.mpr (p.term_mem j).psh.upperSemicontinuousOn).measurable
    exact (continuous_domainWeight n a).measurable.comp hm
  have he (j : ℕ) :
      (∫⁻ z in (Ω : Set (ComplexModel n)), F j z ∂volume) =
      ∫⁻ z in (Ω : Set (ComplexModel n)),
        ENNReal.ofReal (Real.exp (a * |p.term j z| ^ (((n:ℝ) + 1) / n))) ∂volume := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    exact domainWeight_coe _ _ (h0 j z hz)
  simp_rw [← he]
  apply lintegral_tendsto_of_tendsto_of_monotone hf
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    intro i j hij
    dsimp only [F]
    rw [domainWeight_coe n a (h0 i z hz), domainWeight_coe n a (h0 j z hz),
      abs_of_nonpos (h0 i z hz), abs_of_nonpos (h0 j z hz)]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (neg_nonneg.mpr (h0 i z hz)) (neg_le_neg (p.antitone z hz hij))
        (by positivity)) ha))
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    exact ((continuous_domainWeight n a).tendsto _).comp (p.pointwise z hz)

/-- Unnormalized Euclidean endpoint on the E₀ unit energy sublevel,
including the zero function. -/
theorem critical_domain_unit (hn : 0 < n) (hR : 0 < R)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    {u : ComplexModel n → ℝ} (hu : IsE0 Ω u) (hE : boundedEnergy hu ≤ 1) :
    (∫⁻ z in (Ω : Set (ComplexModel n)),
      ENNReal.ofReal (Real.exp ((n:ℝ) * |u z| ^ (((n:ℝ) + 1) / n))) ∂volume) ≤
      volume (ball (0 : ComplexModel n) R) *
        ENNReal.ofReal (criticalConstant n * Real.exp (harmonicConstant n)) := by
  apply euclidean_bound hn hR
  rw [← domainIntegral_dilate hR]
  apply mul_le_mul_right
  exact domain_of_ball hn (critical_ball hn) (dilatedDomain_le_unitBall hR hΩ)
    (isE0_dilate hR hu) ((boundedEnergy_dilate hR hu).trans_le hE)

/-- The unit sublevel of the finite-energy class on an arbitrary bounded
open set, in the KE-ball normalization of the energy. -/
theorem critical_domain_E1 (hn : 0 < n) (hR : 0 < R)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (p : E1Approximation Ω v) (hE : ∀ j, boundedEnergy (p.term_mem j) ≤ 1) :
    (∫⁻ z in (Ω : Set (ComplexModel n)), domainWeight n n (v z) ∂volume) ≤
      volume (ball (0 : ComplexModel n) R) *
        ENNReal.ofReal (criticalConstant n * Real.exp (harmonicConstant n)) :=
  le_of_tendsto' (tendsto_domain_weights hn hΩ p (Nat.cast_nonneg n))
    (fun j => critical_domain_unit hn hR hΩ (p.term_mem j) (hE j))

/-- The manuscript normalization at a common positive finite bound `e`
for the energies of the approximants. -/
def paperWeight (n : ℕ) (e : ℝ≥0∞) : EReal → ℝ≥0∞ :=
  domainWeight n (paperAlpha n / paperNorm n e ^ (((n:ℝ) + 1) / n))

variable {e : ℝ≥0∞}

theorem paperWeight_bot (hn : 0 < n) (he : 0 < e) (hf : e < ⊤) :
    paperWeight n e ⊥ = ∞ := by
  apply domainWeight_bot hn
  have := paperNorm_pos n he hf
  unfold paperAlpha
  positivity

theorem paperWeight_coe (n : ℕ) (he : 0 < e) (hf : e < ⊤) {x : ℝ} (hx : x ≤ 0) :
    paperWeight n e (x : EReal) = ENNReal.ofReal (Real.exp (paperAlpha n *
      |x / paperNorm n e| ^ (((n:ℝ) + 1) / n))) := by
  rw [paperWeight, domainWeight_coe n _ hx, abs_div, abs_of_pos (paperNorm_pos n he hf),
    Real.div_rpow (abs_nonneg x) (paperNorm_pos n he hf).le, div_mul_eq_mul_div, mul_div_assoc]

/-- The endpoint with a common finite energy bound in the normalization
of the manuscript. Rescaling works even for zero terms in the sequence. -/
theorem critical_domain_E1_normalized (hn : 0 < n) (hR : 0 < R)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (p : E1Approximation Ω v) (he : 0 < e) (hf : e < ⊤)
    (hE : ∀ j, boundedEnergy (p.term_mem j) ≤ e) :
    (∫⁻ z in (Ω : Set (ComplexModel n)), paperWeight n e (v z) ∂volume) ≤
      volume (ball (0 : ComplexModel n) R) *
        ENNReal.ofReal (criticalConstant n * Real.exp (harmonicConstant n)) := by
  have hN := paperNorm_pos n he hf
  have ha : 0 ≤ paperAlpha n / paperNorm n e ^ (((n:ℝ) + 1) / n) := by
    unfold paperAlpha
    positivity
  apply le_of_tendsto' (tendsto_domain_weights hn hΩ p ha)
  intro j
  have hp := ENNReal.toReal_pos he.ne' hf.ne
  let c := (e.toReal ^ (1 / ((n:ℝ) + 1)))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hunit : boundedEnergy ((p.term_mem j).const_mul hc) ≤ 1 := by
    rw [boundedEnergy_const_mul (p.term_mem j) hc]
    refine (mul_le_mul_right (hE j) _).trans ?_
    have hr : (e.toReal ^ (1 / ((n:ℝ) + 1))) ^ (n+1) = e.toReal := by
      simpa only [Nat.cast_succ, one_div] using
        Real.rpow_inv_natCast_pow hp.le (Nat.succ_ne_zero n)
    dsimp only [c]
    rw [inv_pow, hr, ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_toReal hf.ne,
        ENNReal.inv_mul_cancel he.ne' hf.ne]
  refine le_trans ?_ (critical_domain_unit hn hR hΩ ((p.term_mem j).const_mul hc) hunit)
  apply lintegral_mono
  intro z
  apply le_of_eq
  have hr : (e.toReal ^ (1 / ((n:ℝ) + 1))) ^ (((n:ℝ) + 1) / n) =
      e.toReal ^ (1 / (n:ℝ)) := by
    rw [← Real.rpow_mul hp.le, one_div, ← mul_div_assoc,
      inv_mul_cancel₀ (by positivity : (n:ℝ) + 1 ≠ 0)]
  dsimp only
  rw [paperNorm_rpow hn, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]
  dsimp only [c]
  rw [Real.inv_rpow (by positivity), hr, paperAlpha]
  congr 2
  field_simp

/-- For a nonzero limit the supremum of the approximating energies
is positive. No equality of suprema for different sequences is used. -/
theorem approximation_energy_pos (hn : 0 < n)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (p : E1Approximation Ω v) (hne : ∃ z ∈ Ω, v z ≠ 0) :
    0 < ⨆ j, boundedEnergy (p.term_mem j) := by
  obtain ⟨z, hz, hne⟩ := hne
  obtain ⟨j, hj⟩ := ((p.pointwise z hz).eventually (eventually_ne_nhds hne)).exists
  refine lt_of_lt_of_le (energy_pos_of_nonzero hn hΩ (p.term_mem j) ⟨z, hz, ?_⟩)
    (le_iSup (fun j => boundedEnergy (p.term_mem j)) j)
  intro h
  exact hj (by simp [h])

/-- The normalization can be chosen canonically relative to any given
approximation. This formulation does not require an energy functional
for arbitrary open sets. -/
theorem critical_domain_E1_paper (hn : 0 < n) (hR : 0 < R)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (p : E1Approximation Ω v) (hne : ∃ z ∈ Ω, v z ≠ 0) :
    (∫⁻ z in (Ω : Set (ComplexModel n)),
      paperWeight n (⨆ j, boundedEnergy (p.term_mem j)) (v z) ∂volume) ≤
      volume (ball (0 : ComplexModel n) R) *
        ENNReal.ofReal (criticalConstant n * Real.exp (harmonicConstant n)) :=
  critical_domain_E1_normalized hn hR hΩ p (approximation_energy_pos hn hΩ p hne)
    p.energyBound (fun j => le_iSup (fun i => boundedEnergy (p.term_mem i)) j)

/-- A finite-energy potential has no poles outside a Lebesgue null set.
Only here is the exceptional set discarded. -/
theorem E1_ae_ne_bot (hn : 0 < n) (hR : 0 < R)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R) (hv : IsE1 Ω v) :
    ∀ᵐ z ∂volume.restrict (Ω : Set (ComplexModel n)), v z ≠ ⊥ := by
  obtain ⟨p⟩ := hv.2
  let e := max 1 (⨆ j, boundedEnergy (p.term_mem j))
  have he : 0 < e := lt_max_of_lt_left zero_lt_one
  have hf : e < ⊤ := max_lt ENNReal.one_lt_top p.energyBound
  have h := critical_domain_E1_normalized hn hR hΩ p he hf
    (fun j => le_max_of_le_right (le_iSup (fun i => boundedEnergy (p.term_mem i)) j))
  have hm : AEMeasurable (fun z => paperWeight n e (v z))
      (volume.restrict (Ω : Set (ComplexModel n))) := by
    apply aemeasurable_restrict_of_measurable_subtype Ω.isOpen.measurableSet
    exact (continuous_domainWeight n _).measurable.comp
      (upperSemicontinuousOn_iff_restrict.mpr hv.1.upperSemicontinuousOn).measurable
  have htop := ae_lt_top' hm
    (h.trans_lt (ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top)).ne
  filter_upwards [htop] with z hz
  intro hz'
  rw [hz', paperWeight_bot hn he hf] at hz
  exact lt_irrefl _ hz

open KEBall.BedfordTaylor
open scoped Distributions

/- The compactly supported comparison argument from
`KEBall.CegrellBoundedEnergy` is local to that file. We record it here
for use with two different approximating sequences. -/
private theorem compact_comparison {u v : ComplexModel n → ℝ} (hu : IsE0 Ω u) (hv : IsE0 Ω v)
    (hle : ∀ x ∈ Ω, u x ≤ v x)
    {K : Set (ComplexModel n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (he : EqOn u v (Ω \ K)) :
    (∫ x, v x ∂topMeasure hu.locallyBoundedPsh) ≤ ∫ x, v x ∂topMeasure hv.locallyBoundedPsh := by
  obtain ⟨W, hWo, hKW, hWΩ, hWc⟩ := exists_open_between_and_isCompact_closure hK Ω.isOpen hKΩ
  obtain ⟨χ, hχrange, hχone⟩ := exists_testFunction_one_on hWc hWΩ
  have hχ (x : ComplexModel n) (hx : x ∈ K) : (χ : ComplexModel n → ℝ) =ᶠ[𝓝 x] 1 := by
    filter_upwards [hWo.mem_nhds (hKW hx)] with y hy
    exact hχone (subset_closure hy)
  let μ := topMeasure hu.locallyBoundedPsh
  let ν := topMeasure hv.locallyBoundedPsh
  have hterm : (∫ x, χ x * v x ∂μ) ≤ ∫ x, χ x * v x ∂ν := by
    dsimp only [μ, ν]
    rw [integral_topMeasure_map, integral_topMeasure_map]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact integral_weightedDiagonalMeasure_mono_of_eq_off_compact hu.locallyBoundedPsh
      hv.locallyBoundedPsh hK hKΩ he hle χ hχ (fun x _ => (hχrange x).1) id
  have hcompl : μ.restrict Kᶜ = ν.restrict Kᶜ :=
    topMeasure_restrict_compl_eq_of_eq_off_compact hu.locallyBoundedPsh hv.locallyBoundedPsh hK he
  have hzero (x : ComplexModel n) (hx : x ∉ Kᶜ) : (1 - χ x) * v x = 0 := by
    rw [show χ x = 1 from (hχ x (by simpa using hx)).eq_of_nhds, sub_self, zero_mul]
  have hcomp : (∫ x, (1 - χ x) * v x ∂μ) = ∫ x, (1 - χ x) * v x ∂ν := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ) hzero,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := ν) hzero, hcompl]
  have hsplit {p : ComplexModel n → ℝ} (hp : IsE0 Ω p) :
      (∫ x, (1 - χ x) * v x ∂topMeasure hp.locallyBoundedPsh) =
        (∫ x, v x ∂topMeasure hp.locallyBoundedPsh) -
          ∫ x, χ x * v x ∂topMeasure hp.locallyBoundedPsh := by
    simp only [sub_mul, one_mul]
    exact integral_sub (hv.integrable_against_topMeasure hp)
      (integrable_test_mul_topMeasure hv.locallyBoundedPsh hp.locallyBoundedPsh χ)
  rw [hsplit hu, hsplit hv] at hcomp
  change (∫ x, v x ∂μ) ≤ ∫ x, v x ∂ν
  linarith

/-- Every E₀ majorant of the limit has energy bounded by the supremum
of the approximating energies. The shifted maxima agree with the lower
potential near the boundary, and adding the shift back gives a decreasing
sequence converging to the majorant, even at poles of the limit. -/
theorem majorant_energy_le (hn : 0 < n)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (p : E1Approximation Ω v)
    {w : ComplexModel n → ℝ} (hw : IsE0 Ω w)
    (hle : ∀ x ∈ Ω, v x ≤ (w x : EReal)) :
    boundedEnergy hw ≤ ⨆ j, boundedEnergy (p.term_mem j) := by
  have hcl : IsCompact (closure (Ω : Set (ComplexModel n))) :=
    (isCompact_closedBall (0 : ComplexModel n) R).of_isClosed_subset isClosed_closure
      (closure_minimal (hΩ.trans ball_subset_closedBall) isClosed_closedBall)
  have hwneg := nonpositive_bounded hn hΩ hw
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have hεAnti : Antitone ε := fun i j hij => one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hεLim : Tendsto ε atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ)
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop 1
  let q (j : ℕ) (x : ComplexModel n) := max (p.term j x) (w x + -ε j)
  have hq (j : ℕ) : IsE0 Ω (q j) ∧
      ∃ K : Set (ComplexModel n), IsCompact K ∧ K ⊆ Ω ∧ EqOn (p.term j) (q j) (Ω \ K) :=
    (p.term_mem j).max_shift hcl hw.locallyBoundedPsh
      (nonpositive_bounded hn hΩ (p.term_mem j)) hwneg (hε j)
  let hqE (j : ℕ) := (hq j).1
  let r (j : ℕ) (x : ComplexModel n) := q j x + ε j
  let hr (j : ℕ) := locallyBoundedPsh_add_const (hqE j).locallyBoundedPsh (ε j)
  have hEq (j : ℕ) (x : ComplexModel n) : r j x = max (p.term j x + ε j) (w x) := by
    change max (p.term j x) (w x + -ε j) + ε j = _
    rw [← max_add_add_right]
    simp only [neg_add_cancel_right]
  have hAnti (x : ComplexModel n) (hx : x ∈ Ω) : Antitone (fun j => r j x) := by
    intro i j hij
    change r j x ≤ r i x
    rw [hEq, hEq]
    exact max_le_max_right _ (add_le_add (p.antitone x hx hij) (hεAnti hij))
  have hLim (x : ComplexModel n) (hx : x ∈ Ω) :
      Tendsto (fun j => r j x) atTop (𝓝 (w x)) := by
    have h := (p.pointwise x hx).max (tendsto_const_nhds (x := (w x : EReal)))
    rw [max_eq_right (hle x hx)] at h
    have h' : Tendsto (fun j => max (p.term j x) (w x)) atTop (𝓝 (w x)) := by
      apply ((EReal.tendsto_toReal (EReal.coe_ne_top _) (EReal.coe_ne_bot _)).comp h).congr
      intro j
      change (max (p.term j x : EReal) (w x : EReal)).toReal = _
      rw [← max_coe_real, EReal.toReal_coe]
    have h'' := h'.add hεLim
    rw [add_zero] at h''
    apply tendsto_const_nhds.squeeze h''
    · intro j
      dsimp only
      rw [hEq]
      exact le_max_right _ _
    · intro j
      dsimp only
      rw [hEq]
      exact max_le (add_le_add (le_max_left _ _) le_rfl)
        ((le_max_right _ _).trans (le_add_of_nonneg_right (hε j).le))
  apply lintegral_energy_le_of_cutoff_bound (topMeasure_compl hw.locallyBoundedPsh)
  intro χ hχ
  have hχnonneg (x : ComplexModel n) : 0 ≤ χ x := (hχ x).1
  have hlim := ENNReal.tendsto_ofReal (tendsto_weightedTopMeasure_of_decreasing
    hw.locallyBoundedPsh hw.locallyBoundedPsh hr hr hAnti hAnti hLim hLim χ).neg
  rw [lintegral_test_energy_eq_ofReal hw.locallyBoundedPsh hwneg χ hχnonneg]
  apply le_of_tendsto' hlim
  intro j
  obtain ⟨K, hK, hKΩ, he⟩ := (hq j).2
  have hcomp := compact_comparison (p.term_mem j) (hqE j) (fun x _ => le_max_left _ _)
    hK hKΩ he
  let μ := topMeasure (p.term_mem j).locallyBoundedPsh
  let ν := topMeasure (hqE j).locallyBoundedPsh
  have hμ : ∀ᵐ x ∂μ, x ∈ Ω := by
    rw [ae_iff]
    exact topMeasure_compl (p.term_mem j).locallyBoundedPsh
  have hν : ∀ᵐ x ∂ν, x ∈ Ω := by
    rw [ae_iff]
    exact topMeasure_compl (hqE j).locallyBoundedPsh
  have hfirst : (∫ x, p.term j x ∂μ) ≤ ∫ x, q j x ∂μ :=
    integral_mono_ae ((p.term_mem j).integrable_against_topMeasure (p.term_mem j))
      ((hqE j).integrable_against_topMeasure (p.term_mem j))
      (hμ.mono fun _ _ => le_max_left _ _)
  have hlast : (∫ x, q j x ∂ν) ≤ ∫ x, χ x * r j x ∂ν := by
    apply integral_mono_ae ((hqE j).integrable_against_topMeasure (hqE j))
      (integrable_test_mul_topMeasure (hr j) (hqE j).locallyBoundedPsh χ)
    filter_upwards [hν] with x hx
    exact (le_mul_of_le_one_left (nonpositive_bounded hn hΩ (hqE j) x hx) (hχ x).2).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hε j).le) (hχnonneg x))
  refine le_trans ?_ (le_iSup (fun i => boundedEnergy (p.term_mem i)) j)
  change ENNReal.ofReal (-(∫ x, χ x * r j x ∂topMeasure (hr j))) ≤
    crossEnergy (p.term_mem j) (p.term j)
  rw [show topMeasure (hr j) = ν from topMeasure_add_const (hqE j).locallyBoundedPsh _,
    crossEnergy_eq_ofReal (p.term_mem j) (p.term_mem j)
      (nonpositive_bounded hn hΩ (p.term_mem j))]
  exact ENNReal.ofReal_le_ofReal (neg_le_neg (hfirst.trans (hcomp.trans hlast)))

/-- Approximation-free energy defined by taking the supremum over
all bounded zero-boundary majorants. -/
def domainEnergy (Ω : Opens (ComplexModel n)) (v : ComplexModel n → EReal) : ℝ≥0∞ :=
  ⨆ (w : ComplexModel n → ℝ) (hw : IsE0 Ω w)
    (_ : ∀ x ∈ Ω, v x ≤ (w x : EReal)), boundedEnergy hw

/-- On a bounded domain the supremum is independent of the approximation. -/
theorem domainEnergy_eq_iSup (hn : 0 < n)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (p : E1Approximation Ω v) :
    domainEnergy Ω v = ⨆ j, boundedEnergy (p.term_mem j) := by
  apply le_antisymm
  · exact iSup_le fun _ => iSup_le fun hw => iSup_le (majorant_energy_le hn hΩ p hw)
  · apply iSup_le
    intro j
    exact le_iSup_of_le (p.term j) (le_iSup_of_le (p.term_mem j)
      (le_iSup_of_le (p.le_term j) le_rfl))

theorem domainEnergy_eq_boundedEnergy (hn : 0 < n)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    {w : ComplexModel n → ℝ} (hw : IsE0 Ω w) :
    domainEnergy Ω (fun x => (w x : EReal)) = boundedEnergy hw := by
  let p : E1Approximation Ω (fun x => (w x : EReal)) :=
    ⟨fun _ => w, fun _ => hw, fun _ _ _ _ _ => le_rfl,
      fun _ _ => tendsto_const_nhds, by simpa only [ciSup_const] using boundedEnergy_lt_top hw⟩
  rw [domainEnergy_eq_iSup hn hΩ p]
  change (⨆ _j : ℕ, boundedEnergy hw) = boundedEnergy hw
  rw [iSup_const]

/-- On the ball the approximation-free energy equals the integral
against the finite-energy Monge–Ampère measure. -/
theorem domainEnergy_ball (hn : 0 < n) (hv : IsE1 (complexUnitBall n) v) :
    domainEnergy (complexUnitBall n) v = energy hv := by
  obtain ⟨p⟩ := hv.2
  rw [domainEnergy_eq_iSup hn (R := 1) (by exact Set.Subset.rfl) p, energy_eq_iSup hn hv p]

theorem domainEnergy_pos_lt_top (hn : 0 < n)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (hv : IsE1 Ω v) (hne : ∃ z ∈ Ω, v z ≠ 0) :
    0 < domainEnergy Ω v ∧ domainEnergy Ω v < ⊤ := by
  obtain ⟨p⟩ := hv.2
  rw [domainEnergy_eq_iSup hn hΩ p]
  exact ⟨approximation_energy_pos hn hΩ p hne, p.energyBound⟩

/-- The Euclidean endpoint for the full finite-energy class, in the
normalization of the manuscript and independent of any approximation. -/
theorem critical_domain_energy (hn : 0 < n) (hR : 0 < R)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (hv : IsE1 Ω v) (hne : ∃ z ∈ Ω, v z ≠ 0) :
    (∫⁻ z in (Ω : Set (ComplexModel n)),
      paperWeight n (domainEnergy Ω v) (v z) ∂volume) ≤
      volume (ball (0 : ComplexModel n) R) *
        ENNReal.ofReal (criticalConstant n * Real.exp (harmonicConstant n)) := by
  obtain ⟨p⟩ := hv.2
  rw [domainEnergy_eq_iSup hn hΩ p]
  exact critical_domain_E1_paper hn hR hΩ p hne

/-- The order on potentials reverses the order on energies. -/
theorem domainEnergy_antitone {u : ComplexModel n → EReal}
    (hle : ∀ z ∈ Ω, u z ≤ v z) :
    domainEnergy Ω v ≤ domainEnergy Ω u := by
  apply iSup_le
  intro w
  apply iSup_le
  intro hw
  apply iSup_le
  intro h
  exact le_iSup_of_le w (le_iSup_of_le hw (le_iSup_of_le
    (show ∀ z ∈ Ω, u z ≤ (w z : EReal) from fun z hz => (hle z hz).trans (h z hz)) le_rfl))

/-- The energies along each defining sequence actually converge to the
same energy, including when the limit potential has poles. -/
theorem tendsto_boundedEnergy (hn : 0 < n)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (p : E1Approximation Ω v) :
    Tendsto (fun j => boundedEnergy (p.term_mem j)) atTop (𝓝 (domainEnergy Ω v)) := by
  rw [domainEnergy_eq_iSup hn hΩ p]
  apply tendsto_atTop_iSup
  intro i j hij
  dsimp only
  rw [← domainEnergy_eq_boundedEnergy hn hΩ (p.term_mem i),
    ← domainEnergy_eq_boundedEnergy hn hΩ (p.term_mem j)]
  exact domainEnergy_antitone (fun z hz => EReal.coe_le_coe_iff.mpr (p.antitone z hz hij))

/-- The intrinsic unit-energy form also covers the zero potential. -/
theorem critical_domain_sublevel (hn : 0 < n) (hR : 0 < R)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (hv : IsE1 Ω v) (he : domainEnergy Ω v ≤ 1) :
    (∫⁻ z in (Ω : Set (ComplexModel n)), domainWeight n n (v z) ∂volume) ≤
      volume (ball (0 : ComplexModel n) R) *
        ENNReal.ofReal (criticalConstant n * Real.exp (harmonicConstant n)) := by
  obtain ⟨p⟩ := hv.2
  rw [domainEnergy_eq_iSup hn hΩ p] at he
  exact critical_domain_E1 hn hR hΩ p (iSup_le_iff.mp he)

/-- Ordinary Lebesgue form of the inequality. We prove integrability,
and only pass to the real representative after proving that the pole
set is null. -/
theorem critical_domain_real (hn : 0 < n) (hR : 0 < R)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (hv : IsE1 Ω v) (hne : ∃ z ∈ Ω, v z ≠ 0) :
    let f := fun z => Real.exp (paperAlpha n *
      |(v z).toReal / paperNorm n (domainEnergy Ω v)| ^ (((n:ℝ) + 1) / n))
    IntegrableOn f Ω volume ∧
      (∫ z in (Ω : Set (ComplexModel n)), f z ∂volume) ≤
        volume.real (ball (0 : ComplexModel n) R) *
          (criticalConstant n * Real.exp (harmonicConstant n)) := by
  intro f
  obtain ⟨p⟩ := hv.2
  obtain ⟨he, hf⟩ := domainEnergy_pos_lt_top hn hΩ hv hne
  have hi := critical_domain_energy hn hR hΩ hv hne
  let μ := volume.restrict (Ω : Set (ComplexModel n))
  have hmeas : AEMeasurable f μ := by
    apply aemeasurable_restrict_of_measurable_subtype Ω.isOpen.measurableSet
    have hm : Measurable (fun z : Ω => (v z).toReal) :=
      measurable_ereal_toReal.comp
        (upperSemicontinuousOn_iff_restrict.mpr hv.1.upperSemicontinuousOn).measurable
    exact (measurable_const.mul ((hm.div_const _).abs.pow_const _)).exp
  have hnonneg : 0 ≤ᵐ[μ] f := Eventually.of_forall fun _ => (Real.exp_pos _).le
  have heq : (∫⁻ z, ENNReal.ofReal (f z) ∂μ) =
      ∫⁻ z, paperWeight n (domainEnergy Ω v) (v z) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, E1_ae_ne_bot hn hR hΩ hv] with z hz hb
    have hcoe := EReal.coe_toReal (hv.1 z hz).ne_top hb
    have hx : (v z).toReal ≤ 0 := by
      rw [← EReal.coe_le_coe_iff, hcoe]
      exact (p.le_term 0 z hz).trans (EReal.coe_le_coe_iff.mpr
        (nonpositive_bounded hn hΩ (p.term_mem 0) z hz))
    exact (paperWeight_coe n he hf hx).symm.trans (congrArg (paperWeight n _) hcoe)
  have hbound := heq.trans_le hi
  have hfin := hbound.trans_lt (ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top)
  have hInt : Integrable f μ :=
    ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnonneg).mpr hfin⟩
  refine ⟨hInt, ?_⟩
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top).ne hbound
  have hC : 0 < criticalConstant n := endpointConstant_pos _
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hnonneg,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at hr
  exact hr

end CriticalMT

