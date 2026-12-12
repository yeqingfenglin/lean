import CriticalMT.TruncationApprox
import CriticalMT.TruncationTransfer

/-!
# Bounded obstacles without a continuity assumption

For the double obstacle, use min(a,b) = a + b − max(a,b). For the zero
extension, test locally against the original function on its own domain,
and against arbitrarily small negative constants off compact subsets.
-/

set_option autoImplicit false

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace CriticalMT

open KEBall KEBall.BedfordTaylor KEBall.Cegrell
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocallyBoundedPshOn)

variable {n : ℕ} {Ω : Opens (ComplexModel n)} {u v : ComplexModel n → ℝ}

/-- Contact with a local PSH minorant. -/
theorem LocalContact.le {f : ComplexModel n → ℝ}
    {hv : IsLocallyBoundedPshOn (complexUnitBall n) v} (hc : LocalContact f hv)
    (hΩ : Ω ≤ complexUnitBall n) (hu : IsLocallyBoundedPshOn Ω u)
    (huf : ∀ x ∈ Ω, u x ≤ f x) :
    ∀ᵐ x ∂topMeasure hv, x ∈ Ω → u x ≤ v x := by
  simpa only [zero_add] using hc Ω hΩ u (fun _ => 0) hu (locallyBoundedPsh_const 0)
    (fun x hx => by simpa only [sub_zero] using huf x hx)

private theorem zeroExtension_off_contact (hΩ : Ω ≤ complexUnitBall n)
    (hu : IsE0 Ω u)
    (hv : IsLocallyBoundedPshOn (complexUnitBall n) v)
    (hc : LocalContact ((Ω : Set (ComplexModel n)).indicator u) hv) :
    topMeasure hv {x ∈ complexUnitBall n | v x < (Ω : Set (ComplexModel n)).indicator u x} = 0 := by
  let B := complexUnitBall n
  let f := (Ω : Set (ComplexModel n)).indicator u
  have hi : ∀ᵐ x ∂topMeasure hv, x ∈ Ω → u x ≤ v x :=
    hc.le hΩ hu.locallyBoundedPsh (fun _ hx => (indicator_of_mem hx u).ge)
  have he (ε : ℝ) (hε : 0 < ε) : ∀ᵐ x ∂topMeasure hv, x ∈ B → x ∉ Ω → -ε ≤ v x := by
    obtain ⟨K, hK, hKΩ, hsmall⟩ := compact_level hΩ hu hε
    let W : Opens (ComplexModel n) := ⟨(B : Set (ComplexModel n)) \ K, B.isOpen.sdiff hK.isClosed⟩
    have hWB : W ≤ B := fun _ hx => hx.1
    have hlow (x) (hx : x ∈ W) : -ε ≤ f x := by
      by_cases hxΩ : x ∈ Ω
      · rw [show f x = u x from indicator_of_mem hxΩ _]
        exact (abs_le.mp (hsmall x ⟨hxΩ, hx.2⟩)).1
      · rw [show f x = 0 from indicator_of_notMem hxΩ _]
        exact neg_nonpos.mpr hε.le
    filter_upwards [hc.le hWB (locallyBoundedPsh_const (-ε)) hlow] with x hx hxB hxΩ
    exact hx ⟨hxB, fun h => hxΩ (hKΩ h)⟩
  let ε (j : ℕ) := 1 / ((j : ℝ) + 1)
  have hε (j) : 0 < ε j := by dsimp [ε]; positivity
  have hlim : Tendsto ε atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ)
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop 1
  have hae : ∀ᵐ x ∂topMeasure hv, ¬ (x ∈ B ∧ v x < f x) := by
    filter_upwards [hi, ae_all_iff.mpr (fun j => he (ε j) (hε j))] with x hx hj h
    apply (not_lt_of_ge _ h.2)
    by_cases hxΩ : x ∈ Ω
    · rw [show f x = u x from indicator_of_mem hxΩ _]
      exact hx hxΩ
    · rw [show f x = 0 from indicator_of_notMem hxΩ _]
      simpa only [neg_zero] using le_of_tendsto' hlim.neg (fun j => hj j h.1 hxΩ)
  rw [ae_iff] at hae
  simpa only [not_not] using hae

set_option maxHeartbeats 500000 in
/-- Every E₀ potential on an open subset of the ball has a subextension
to the whole ball with no increase of energy or Monge–Ampère measure. -/
theorem exists_subextension (hn : 0 < n) (hΩ : Ω ≤ complexUnitBall n)
    (hu : IsE0 Ω u) :
    ∃ v : ComplexModel n → ℝ, ∃ hv : IsE0 (complexUnitBall n) v,
      (∀ x ∈ Ω, v x ≤ u x) ∧
      topMeasure hv.locallyBoundedPsh ≤ topMeasure hu.locallyBoundedPsh ∧
      boundedEnergy hv ≤ boundedEnergy hu := by
  let B := complexUnitBall n
  let f := (Ω : Set (ComplexModel n)).indicator u
  have hu0 := nonpositive_subdomain hn hΩ hu
  have hf0 (x) : f x ≤ 0 := by
    by_cases hx : x ∈ Ω
    · simpa only [f, indicator_of_mem hx] using hu0 x hx
    · simp only [f, indicator_of_notMem hx, le_refl]
  have hf : UpperSemicontinuousOn (fun x => (f x : EReal)) B := by
    intro x _ a ha
    by_cases hx : x ∈ Ω
    · have hEq (y) (hy : y ∈ Ω) : f y = u y := indicator_of_mem hy _
      have hEvt : ∀ᶠ y in 𝓝[Ω] x, (u y : EReal) < a :=
        hu.psh.upperSemicontinuousOn x hx a (by simpa only [hEq x hx] using ha)
      rw [Ω.isOpen.nhdsWithin_eq hx] at hEvt
      apply Eventually.filter_mono nhdsWithin_le_nhds
      filter_upwards [hEvt, Ω.isOpen.mem_nhds hx] with y hy hy'
      simpa only [hEq y hy'] using hy
    · have ha0 : (0 : EReal) < a := by simpa [f, indicator_of_notMem hx] using ha
      exact Eventually.of_forall fun y => (EReal.coe_le_coe_iff.mpr (hf0 y)).trans_lt ha0
  obtain ⟨M, hM⟩ := hu.bounded
  have hmf (x) (_ : x ∈ B) : -|M| ≤ f x := by
    by_cases hx : x ∈ Ω
    · rw [show f x = u x from indicator_of_mem hx _]
      exact (neg_le_neg (le_abs_self _)).trans (abs_le.mp (hM x hx)).1
    · rw [show f x = 0 from indicator_of_notMem hx _]
      exact neg_nonpos.mpr (abs_nonneg _)
  obtain ⟨v, hv, hvb, hvf, hgreat, hc⟩ :=
    exists_local_contact_envelope hn hf hmf (fun x _ => hf0 x)
  have hv0 (x) (hx : x ∈ B) : v x ≤ 0 := (hvf x hx).trans (hf0 x)
  have hboundary := subextension_boundary hΩ hu hv0 hgreat
  have hoff := zeroExtension_off_contact hΩ hu hv hc
  obtain ⟨hvE, hμ, hle⟩ := IsE0.of_zeroExtendedObstacle_contact hn hu hu0 hΩ hv hvb hvf
    hboundary hoff
  exact ⟨v, hvE, hle, hμ, subextension_energy hΩ hu hvE hle hμ hoff⟩

private theorem min_upperSemicontinuousOn {g : ComplexModel n → ℝ}
    (hu : IsLocallyBoundedPshOn Ω u) (hg : IsLocallyBoundedPshOn Ω g) :
    UpperSemicontinuousOn (fun x => ((min (u x) (g x) : ℝ) : EReal)) Ω := by
  have he : (fun x => ((min (u x) (g x) : ℝ) : EReal)) =
      (fun x => (u x : EReal)) ⊓ (fun x => (g x : EReal)) := by
    funext x
    change ((min (u x) (g x) : ℝ) : EReal) = min (u x : EReal) (g x : EReal)
    rcases le_total (u x) (g x) with h | h
    · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
    · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]
  rw [he]
  exact hu.1.upperSemicontinuousOn.inf hg.1.upperSemicontinuousOn

set_option maxHeartbeats 500000 in
/-- The two-level test for all bounded Cegrell potentials. -/
theorem exists_double_obstacle_bounded (hn : 0 < n) (hu : IsE0 (complexUnitBall n) u)
    {s : ℝ} (hs : 0 ≤ s) :
    ∃ v : ComplexModel n → ℝ, ∃ hv : IsE0 (complexUnitBall n) v,
      (∀ x ∈ complexUnitBall n, v x ≤ u x) ∧
      (∀ x ∈ complexUnitBall n, v x ≤ 2 * u x + s) ∧
      (∫⁻ x, ENNReal.ofReal (u x - v x) ∂topMeasure hv.locallyBoundedPsh) ≤
        ENNReal.ofReal ((2 : ℝ) ^ n) *
          (∫⁻ x, ENNReal.ofReal (-u x - s) ∂topMeasure hu.locallyBoundedPsh) := by
  let B := complexUnitBall n
  let g := fun x => 2 * u x + s
  let f := fun x => min (u x) (g x)
  have hu0 := hu.nonpositive_unitBall hn
  have hu2 := hu.const_mul (show (0 : ℝ) < 2 by norm_num)
  have hg : IsLocallyBoundedPshOn B g := locallyBoundedPsh_add_const hu2.locallyBoundedPsh s
  have h2f (x) (hx : x ∈ B) : 2 * u x ≤ f x :=
    le_min (by linarith [hu0 x hx]) (le_add_of_nonneg_right hs)
  have hf0 (x) (hx : x ∈ B) : f x ≤ 0 := (min_le_left _ _).trans (hu0 x hx)
  obtain ⟨M, hM⟩ := hu2.bounded
  have hl (x) (hx : x ∈ B) : -M ≤ f x := (abs_le.mp (hM x hx)).1.trans (h2f x hx)
  obtain ⟨v, hv, _, hvf, hgreat, hc⟩ := exists_local_contact_envelope hn
    (min_upperSemicontinuousOn hu.locallyBoundedPsh hg) hl hf0
  have hvE0 := hu2.of_ge hn hv (fun x hx => (hvf x hx).trans (hf0 x hx))
    (hgreat _ hu2.locallyBoundedPsh h2f)
  have he (x) : u x + g x - max (u x) (g x) = f x := by
    dsimp only [f]
    rcases le_total (u x) (g x) with h | h
    · rw [min_eq_left h, max_eq_right h]; ring
    · rw [min_eq_right h, max_eq_left h]; ring
  have hle := hc B le_rfl _ _ (locallyBoundedPsh_add hu.locallyBoundedPsh hg)
    (locallyBoundedPsh_max hu.locallyBoundedPsh hg) (fun x _ => (he x).le)
  have hoff : topMeasure hv {x ∈ B | v x < f x} = 0 := by
    have hae : ∀ᵐ x ∂topMeasure hv, ¬(x ∈ B ∧ v x < f x) := by
      filter_upwards [hle] with x hx h
      exact (not_lt_of_ge ((he x).symm.le.trans (by linarith only [hx h.1]))) h.2
    rw [ae_iff] at hae
    simpa only [not_not] using hae
  exact ⟨v, hvE0, fun x hx => (hvf x hx).trans (min_le_left _ _),
    fun x hx => (hvf x hx).trans (min_le_right _ _),
    double_obstacle_integral hu.locallyBoundedPsh hv hvf hoff⟩

end CriticalMT
