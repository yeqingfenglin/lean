import CriticalMT.TruncationContinuous
import KEBall.CegrellObstacleSubextension
import KEBall.CegrellQuadratic
import KEBall.BedfordTaylorDomination

/-!
# Transfer from a subdomain to the unit ball

No regularity of the smaller domain is needed. It may meet the unit
sphere. Compact sublevel sets give a separate lower barrier for each
boundary error, and contact domination controls the entire energy.
-/

set_option autoImplicit false

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

namespace CriticalMT

open KEBall KEBall.BedfordTaylor KEBall.Cegrell
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocallyBoundedPshOn)

variable {n : ℕ} {Ω : Opens (ComplexModel n)} {u v : ComplexModel n → ℝ}

theorem compact_level (hΩ : Ω ≤ complexUnitBall n)
    (hu : IsE0 Ω u) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set (ComplexModel n), IsCompact K ∧ K ⊆ Ω ∧
      ∀ x ∈ (Ω : Set (ComplexModel n)) \ K, |u x| ≤ ε := by
  let A := {x ∈ Ω | ε < |u x|}
  have hA : A ⊆ Ω := fun _ hx => hx.1
  refine ⟨closure A, (isCompact_closure_complexUnitBall n).of_isClosed_subset
    isClosed_closure (closure_mono (hA.trans hΩ)), ?_, ?_⟩
  · intro x hx
    by_contra hxΩ
    have hxFront : x ∈ frontier (Ω : Set (ComplexModel n)) := by
      rw [frontier, Ω.isOpen.interior_eq]
      exact ⟨closure_mono hA hx, hxΩ⟩
    have : NeBot (𝓝[A] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
    have hlim : Tendsto u (𝓝[A] x) (𝓝 0) :=
      (hu.boundary x hxFront).mono_left (nhdsWithin_mono x hA)
    have hmem : ∀ᶠ y in 𝓝[A] x, y ∈ A := self_mem_nhdsWithin
    obtain ⟨y, hy, hy'⟩ := (hmem.and
      (hlim.abs.eventually_lt_const (show |(0 : ℝ)| < ε by simpa using hε))).exists
    exact (not_lt_of_ge hy.2.le) hy'
  · intro x hx
    exact le_of_not_gt fun h => hx.2 (subset_closure (show x ∈ A from ⟨hx.1, h⟩))

/-- The sign of an E₀ potential follows from comparison with zero. -/
theorem nonpositive_subdomain (hn : 0 < n) (hΩ : Ω ≤ complexUnitBall n)
    (hu : IsE0 Ω u) : ∀ x ∈ Ω, u x ≤ 0 := by
  apply le_of_topMeasure_le hn (locallyBoundedPsh_const 0) hu.locallyBoundedPsh
  · rw [topMeasure_const hn]
    simp
  · rw [topMeasure_const hn]
    exact bot_le
  · refine ⟨1, fun x hx => ?_⟩
    exact (sub_nonpos.mp (ballQuadratic_neg n (hΩ hx)).le)
  · intro ε hε
    obtain ⟨K, hK, hKΩ, hsmall⟩ := compact_level hΩ hu hε
    exact ⟨K, hK, hKΩ, fun x hx => sub_nonpos.mpr ((le_abs_self _).trans (hsmall x hx))⟩

private theorem boundary_barrier (hΩ : Ω ≤ complexUnitBall n)
    (hu : IsE0 Ω u) {ε : ℝ} (hε : 0 < ε) :
    ∃ A > 0, ∀ x ∈ complexUnitBall n,
      A * ballQuadratic n x + -ε ≤ (Ω : Set (ComplexModel n)).indicator u x := by
  obtain ⟨K, hK, hKΩ, hsmall⟩ := compact_level hΩ hu hε
  obtain ⟨M, hM⟩ := hu.bounded
  have hc : Continuous (fun x => -ballQuadratic n x) :=
    ((continuous_norm.pow 2).sub continuous_const).neg
  obtain ⟨η, hη, hηK⟩ := hK.exists_forall_le' hc.continuousOn
    (a := 0) (fun x hx => neg_pos.mpr (ballQuadratic_neg n (hΩ (hKΩ hx))))
  let A := (|M| + 1) / η
  have hA : 0 < A := div_pos (by positivity) hη
  have hAη : A * η = |M| + 1 := div_mul_cancel₀ _ hη.ne'
  refine ⟨A, hA, fun x hx => ?_⟩
  have hneg := mul_nonpos_of_nonneg_of_nonpos hA.le (ballQuadratic_neg n hx).le
  by_cases hxΩ : x ∈ Ω
  · rw [indicator_of_mem hxΩ]
    by_cases hxK : x ∈ K
    · have h := mul_le_mul_of_nonneg_left (hηK x hxK) hA.le
      rw [hAη, mul_neg] at h
      linarith only [h, hε, le_abs_self M, (abs_le.mp (hM x hxΩ)).1]
    · linarith only [hneg, (abs_le.mp (hsmall x ⟨hxΩ, hxK⟩)).1]
  · rw [indicator_of_notMem hxΩ]
    linarith only [hneg, hε]

theorem subextension_boundary (hΩ : Ω ≤ complexUnitBall n)
    (hu : IsE0 Ω u) (hv0 : ∀ x ∈ complexUnitBall n, v x ≤ 0)
    (hgreat : ∀ w : ComplexModel n → ℝ, IsLocallyBoundedPshOn (complexUnitBall n) w →
      (∀ x ∈ complexUnitBall n, w x ≤ (Ω : Set (ComplexModel n)).indicator u x) →
      ∀ x ∈ complexUnitBall n, w x ≤ v x) :
    ∀ z ∈ frontier (complexUnitBall n : Set (ComplexModel n)),
      Tendsto v (𝓝[complexUnitBall n] z) (𝓝 0) := by
  intro z hz
  have hmem : ∀ᶠ x in 𝓝[complexUnitBall n] z, x ∈ complexUnitBall n := self_mem_nhdsWithin
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨A, hA, hbar⟩ := boundary_barrier hΩ hu (half_pos (neg_pos.mpr hb))
    have hρ := (ballQuadratic_isE0 n).const_mul hA
    have hlow := hgreat _ (locallyBoundedPsh_add_const hρ.locallyBoundedPsh (-(-b / 2))) hbar
    have ht := (hρ.boundary z hz).add_const (-(-b / 2))
    have hlt : b < 0 + -(-b / 2) := by linarith
    filter_upwards [hmem, ht.eventually_const_lt hlt] with x hx hx'
    exact hx'.trans_le (hlow x hx)
  · intro b hb
    exact hmem.mono fun x hx => (hv0 x hx).trans_lt hb

theorem subextension_energy (hΩ : Ω ≤ complexUnitBall n)
    (hu : IsE0 Ω u) (hv : IsE0 (complexUnitBall n) v)
    (hle : ∀ x ∈ Ω, v x ≤ u x)
    (hμ : topMeasure hv.locallyBoundedPsh ≤ topMeasure hu.locallyBoundedPsh)
    (hoff : topMeasure hv.locallyBoundedPsh
      {x ∈ complexUnitBall n | v x < (Ω : Set (ComplexModel n)).indicator u x} = 0) :
    boundedEnergy hv ≤ boundedEnergy hu := by
  let μ := topMeasure hv.locallyBoundedPsh
  have hdom : ∀ᵐ x ∂μ, x ∈ Ω := by
    rw [ae_iff]
    exact le_antisymm ((hμ _).trans_eq (topMeasure_compl hu.locallyBoundedPsh)) bot_le
  have hae : ∀ᵐ x ∂μ, ¬(x ∈ complexUnitBall n ∧
      v x < (Ω : Set (ComplexModel n)).indicator u x) := by
    rw [ae_iff]
    simpa only [not_not] using hoff
  have heq : (fun x => ENNReal.ofReal (-v x)) =ᵐ[μ] (fun x => ENNReal.ofReal (-u x)) := by
    filter_upwards [hdom, hae] with x hx hx'
    have h : (Ω : Set (ComplexModel n)).indicator u x ≤ v x :=
      le_of_not_gt fun h => hx' ⟨hΩ hx, h⟩
    rw [indicator_of_mem hx] at h
    rw [(hle x hx).antisymm h]
  unfold boundedEnergy
  rw [lintegral_congr_ae heq]
  exact lintegral_mono' hμ le_rfl

set_option maxHeartbeats 500000 in
/-- Energy-decreasing subextension of a continuous bounded Cegrell potential
from any open subset of the unit ball. -/
theorem exists_subextension_of_continuousOn (hn : 0 < n) (hΩ : Ω ≤ complexUnitBall n)
    (hu : IsE0 Ω u) (hc : ContinuousOn u Ω) :
    ∃ v : ComplexModel n → ℝ, ∃ hv : IsE0 (complexUnitBall n) v,
      ContinuousOn v (complexUnitBall n) ∧ (∀ x ∈ Ω, v x ≤ u x) ∧
      topMeasure hv.locallyBoundedPsh ≤ topMeasure hu.locallyBoundedPsh ∧
      boundedEnergy hv ≤ boundedEnergy hu := by
  let B := complexUnitBall n
  let f := (Ω : Set (ComplexModel n)).indicator u
  have hu0 := nonpositive_subdomain hn hΩ hu
  have hf : Continuous f := continuous_zeroExtension hu hc
  have hf0 (x) (_ : x ∈ B) : f x ≤ 0 := by
    by_cases hx : x ∈ Ω
    · simpa only [f, indicator_of_mem hx] using hu0 x hx
    · simp only [f, indicator_of_notMem hx, le_refl]
  obtain ⟨v, hv, hvf, hgreat⟩ := exists_envelope hf hf0
  obtain ⟨hvc, hoff⟩ := continuous_envelope_contact hn hf hf0 hv hvf hgreat
  have hv0 (x) (hx : x ∈ B) : v x ≤ 0 := (hvf x hx).trans (hf0 x hx)
  have hboundary := subextension_boundary hΩ hu hv0 hgreat
  obtain ⟨M, hM⟩ := hu.bounded
  have hmf (x) (_ : x ∈ B) : -|M| ≤ f x := by
    by_cases hx : x ∈ Ω
    · rw [show f x = u x from indicator_of_mem hx _]
      exact (neg_le_neg (le_abs_self _)).trans (abs_le.mp (hM x hx)).1
    · rw [show f x = 0 from indicator_of_notMem hx _]
      exact neg_nonpos.mpr (abs_nonneg _)
  have hmv := hgreat _ (locallyBoundedPsh_const (-|M|)) hmf
  have hvb : ∃ C : ℝ, ∀ x ∈ B, |v x| ≤ C :=
    ⟨|M|, fun x hx => by rw [abs_of_nonpos (hv0 x hx)]; exact neg_le.mp (hmv x hx)⟩
  obtain ⟨hvE, hμ, hle⟩ := IsE0.of_zeroExtendedObstacle_contact hn hu hu0 hΩ hv hvb hvf
    hboundary hoff
  exact ⟨v, hvE, hvc, hle, hμ, subextension_energy hΩ hu hvE hle hμ hoff⟩

end CriticalMT
