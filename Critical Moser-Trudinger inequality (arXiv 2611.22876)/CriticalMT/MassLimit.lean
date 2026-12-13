import CriticalMT.WeightedComparison
import CriticalMT.Translation
/-!
# Intrinsic weighted mass of a decreasing finite-mass limit

An order comparison on compact perturbations, followed by a decreasing
limit of shifted maxima, gives the same mass on every defining sequence.
-/
set_option autoImplicit false
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions Topology ENNReal
open KEBall KEBall.BedfordTaylor KEBall.Cegrell PshLines
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocallyBoundedPshOn)
noncomputable section
namespace CriticalMT
variable {n : ℕ} {Ω : Opens (ComplexModel n)} {R M : ℝ}
  {v : ComplexModel n → EReal} {f w : ComplexModel n → ℝ}

namespace MassApproximation

theorem le_term (p : MassApproximation Ω v M) (j : ℕ) (x : ComplexModel n) (hx : x ∈ Ω) :
    v x ≤ (p.term j x : EReal) := by
  apply le_of_tendsto (p.pointwise x hx)
  filter_upwards [eventually_ge_atTop j] with k hk
  exact EReal.coe_le_coe_iff.mpr (p.antitone x hx hk)

end MassApproximation

namespace FiniteMass

def wt (f : ComplexModel n → ℝ) {w : ComplexModel n → ℝ} (hw : IsE0 Ω w) :=
  ENNReal.ofReal (-(∫ x, f x ∂topMeasure hw.locallyBoundedPsh))

def total (Ω : Opens (ComplexModel n)) (v : ComplexModel n → EReal) (f : ComplexModel n → ℝ) :=
  ⨆ (w : ComplexModel n → ℝ) (hw : IsE0 Ω w)
     (_ : ∀ x ∈ Ω, v x ≤ (w x : EReal)), wt f hw

theorem carried {u : ComplexModel n → ℝ} (hu : IsE0 Ω u) :
    ∀ᵐ x ∂topMeasure hu.locallyBoundedPsh, x ∈ Ω := by
  rw [ae_iff]; exact topMeasure_compl hu.locallyBoundedPsh

theorem integ (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (hf : Continuous f) {u : ComplexModel n → ℝ} (hu : IsE0 Ω u) :
    Integrable f (topMeasure hu.locallyBoundedPsh) := by
  let μ := topMeasure hu.locallyBoundedPsh
  let : IsFiniteMeasure μ := ⟨hu.finiteMass⟩
  have he : μ.restrict (closedBall 0 R) = μ := Measure.restrict_eq_self_of_ae_mem
    ((carried hu).mono fun _ hx => ball_subset_closedBall (hΩ hx))
  have hi : IntegrableOn f (closedBall 0 R) μ :=
    hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  rwa [IntegrableOn, he] at hi

theorem majorant_le (hn : 0 < n)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (hf : Continuous f) (hpsh : IsLocallyBoundedPshOn Ω f) (hneg : ∀ x ∈ Ω, f x ≤ 0)
    (p : MassApproximation Ω v M)
    (hw : IsE0 Ω w) (hle : ∀ x ∈ Ω, v x ≤ (w x : EReal)) :
    wt f hw ≤ ⨆ j, wt f (p.mem j) := by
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
    (p.mem j).max_shift hcl hw.locallyBoundedPsh
      (nonpositive_bounded hn hΩ (p.mem j)) hwneg (hε j)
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
  have hfn : 0 ≤ᵐ[topMeasure hw.locallyBoundedPsh] (fun x => -f x) :=
    (carried hw).mono fun x hx => neg_nonneg.mpr (hneg x hx)
  unfold wt
  rw [← integral_neg, ofReal_integral_eq_lintegral_ofReal (f := fun x => -f x) (integ hΩ hf hw).neg hfn]
  apply lintegral_energy_le_of_cutoff_bound (topMeasure_compl hw.locallyBoundedPsh)
  intro χ hχ
  have hnonneg : 0 ≤ᵐ[topMeasure hw.locallyBoundedPsh] (fun x => -(χ x * f x)) :=
    (carried hw).mono fun x hx =>
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hχ x).1 (hneg x hx))
  simp only [mul_neg]
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x => -(χ x * f x))
    (integrable_test_mul_topMeasure hpsh hw.locallyBoundedPsh χ).neg hnonneg, integral_neg]
  have ht := (tendsto_weightedTopMeasure_of_decreasing hpsh hw.locallyBoundedPsh
    (fun _ : ℕ => hpsh) hr (fun _ _ _ _ _ => le_rfl) hAnti
    (fun _ _ => tendsto_const_nhds) hLim χ).neg
  apply le_of_tendsto' (ENNReal.tendsto_ofReal ht)
  intro j
  apply le_iSup_of_le j
  apply ENNReal.ofReal_le_ofReal
  apply neg_le_neg
  obtain ⟨K,hK,hKΩ,he⟩ := (hq j).2
  rw [show topMeasure (hr j) = topMeasure (hqE j).locallyBoundedPsh from
    topMeasure_add_const (hqE j).locallyBoundedPsh _]
  refine (compact_weighted_comparison (p.mem j) (hqE j) hpsh (fun hu => integ hΩ hf hu)
    (fun _ _ => le_max_left _ _) hK hKΩ he).trans ?_
  apply integral_mono_ae (integ hΩ hf (hqE j)) (integrable_test_mul_topMeasure hpsh _ χ)
  filter_upwards [carried (hqE j)] with x hx
  exact le_mul_of_le_one_left (hneg x hx) (hχ x).2

theorem total_eq (hn : 0 < n)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (hf : Continuous f) (hpsh : IsLocallyBoundedPshOn Ω f) (hneg : ∀ x ∈ Ω, f x ≤ 0)
    (p : MassApproximation Ω v M) :
    total Ω v f = ⨆ j, wt f (p.mem j) := by
  apply le_antisymm
  · exact iSup_le fun _ => iSup_le fun hw => iSup_le (majorant_le hn hΩ hf hpsh hneg p hw)
  exact iSup_le fun j => le_iSup_of_le (p.term j)
    (le_iSup_of_le (p.mem j) (le_iSup_of_le (p.le_term j) le_rfl))

theorem wt_mono (hn : 0 < n)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (hf : Continuous f) (hpsh : IsLocallyBoundedPshOn Ω f) (hneg : ∀ x ∈ Ω, f x ≤ 0)
    (p : MassApproximation Ω v M) : Monotone (fun j => wt f (p.mem j)) := by
  intro i j hij
  let p' : MassApproximation Ω (fun x => (p.term j x : EReal)) M :=
    ⟨fun _ => p.term j, fun _ => p.mem j, fun _ _ _ _ _ => le_rfl,
      fun _ _ => tendsto_const_nhds, fun _ => p.mass j⟩
  refine (majorant_le hn hΩ hf hpsh hneg p' (p.mem i)
    (fun x hx => EReal.coe_le_coe_iff.mpr (p.antitone x hx hij))).trans ?_
  exact iSup_le fun _ => le_rfl

theorem tendsto_wt (hn : 0 < n)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (hf : Continuous f) (hpsh : IsLocallyBoundedPshOn Ω f) (hneg : ∀ x ∈ Ω, f x ≤ 0)
    (p : MassApproximation Ω v M) :
    Tendsto (fun j => wt f (p.mem j)) atTop (𝓝 (total Ω v f)) := by
  rw [total_eq hn hΩ hf hpsh hneg p]
  exact tendsto_atTop_iSup (wt_mono hn hΩ hf hpsh hneg p)

theorem wt_const (hw : IsE0 Ω w) :
    wt (fun _ => -1) hw = topMeasure hw.locallyBoundedPsh univ := by
  rw [wt, integral_const, smul_eq_mul, mul_neg_one, neg_neg, Measure.real,
    ENNReal.ofReal_toReal hw.finiteMass.ne]

/-- The KE-ball normalization of the total mass. -/
def mass (Ω : Opens (ComplexModel n)) (v : ComplexModel n → EReal) :=
  total Ω v (fun _ => -1)

theorem mass_eq (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (p : MassApproximation Ω v M) :
    mass Ω v = ⨆ j, topMeasure (p.mem j).locallyBoundedPsh univ := by
  rw [mass, total_eq hn hΩ continuous_const (locallyBoundedPsh_const (-1)) (by intros; norm_num) p]
  simp_rw [wt_const]

theorem mass_bound (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (p : MassApproximation Ω v M) :
    mass Ω v ≤ ENNReal.ofReal (M / (2 * Real.pi)^n) := by
  rw [mass_eq hn hΩ p]
  exact iSup_le p.mass

end FiniteMass
end CriticalMT
