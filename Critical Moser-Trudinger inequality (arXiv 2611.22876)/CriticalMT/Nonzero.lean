import KEBall.CegrellBoundedEnergy
import KEBall.BedfordTaylorDomination
import KEBall.BedfordTaylorContact
import KEBall.BedfordTaylorObstacleContact

/-! # Nondegeneracy of the energy on bounded domains -/

set_option autoImplicit false
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology
open KEBall KEBall.BedfordTaylor KEBall.Cegrell
open PshLines.FirstPass (ComplexModel)

namespace CriticalMT

variable {n : ℕ} {Ω : Opens (ComplexModel n)} {u : ComplexModel n → ℝ} {R : ℝ}

private theorem compact_level_ball (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (hu : IsE0 Ω u) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set (ComplexModel n), IsCompact K ∧ K ⊆ Ω ∧
      ∀ x ∈ (Ω : Set (ComplexModel n)) \ K, |u x| ≤ ε := by
  let A := {x ∈ Ω | ε < |u x|}
  have hA : A ⊆ Ω := fun _ hx => hx.1
  refine ⟨closure A, (isCompact_closedBall (0 : ComplexModel n) R).of_isClosed_subset
    isClosed_closure (closure_minimal ((hA.trans hΩ).trans ball_subset_closedBall) isClosed_closedBall), ?_, ?_⟩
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

private theorem bounded_domain (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R) :
    ∃ C : ℝ, ∀ x ∈ Ω, ‖x‖ ^ 2 ≤ C := by
  refine ⟨R^2, fun x hx => ?_⟩
  exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp (hΩ hx)).le _

theorem nonpositive_bounded (hn : 0 < n)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R) (hu : IsE0 Ω u) :
    ∀ x ∈ Ω, u x ≤ 0 := by
  refine le_of_topMeasure_le hn (locallyBoundedPsh_const 0) hu.locallyBoundedPsh ?_ ?_ (bounded_domain hΩ) ?_
  · rw [topMeasure_const hn]; simp
  · rw [topMeasure_const hn]; exact Measure.zero_le _
  · intro ε hε
    obtain ⟨K, hK, hKΩ, hsmall⟩ := compact_level_ball hΩ hu hε
    exact ⟨K, hK, hKΩ, fun x hx => sub_nonpos.mpr ((le_abs_self _).trans (hsmall x hx))⟩

/-- If the energy vanishes then the Monge–Ampère mass is concentrated on
the contact set with the zero potential. Contact domination and comparison
then imply vanishing everywhere on the domain. -/
theorem energy_pos_of_nonzero (hn : 0 < n)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R) (hu : IsE0 Ω u)
    (hne : ∃ x ∈ Ω, u x ≠ 0) : 0 < boundedEnergy hu := by
  have hb := bounded_domain hΩ
  have hnpu := nonpositive_bounded hn hΩ hu
  by_contra! hz
  have hzero : boundedEnergy hu = 0 := nonpos_iff_eq_zero.mp hz
  let μ := topMeasure hu.locallyBoundedPsh
  have hμ : ∀ᵐ x ∂μ, x ∈ Ω := by
    rw [ae_iff]; exact topMeasure_compl hu.locallyBoundedPsh
  have hm : AEMeasurable (fun x => ENNReal.ofReal (-u x)) μ :=
    (hu.integrable_against_topMeasure hu).neg.aemeasurable.ennreal_ofReal
  have hcontact : ∀ᵐ x ∂μ, x ∈ {x ∈ Ω | u x = 0} := by
    filter_upwards [hμ, (lintegral_eq_zero_iff' hm).mp hzero] with x hx he
    change ENNReal.ofReal (-u x) = 0 at he
    exact ⟨hx, (hnpu x hx).antisymm (neg_nonpos.mp (ENNReal.ofReal_eq_zero.mp he))⟩
  have hle := topMeasure_restrict_contact_le hu.locallyBoundedPsh (locallyBoundedPsh_const 0) hnpu
  dsimp only at hle
  rw [Measure.restrict_eq_self_of_ae_mem hcontact] at hle
  have hnn : ∀ x ∈ Ω, 0 ≤ u x := by
    apply le_of_topMeasure_le hn hu.locallyBoundedPsh (locallyBoundedPsh_const 0)
      hu.finiteMass (hle.trans Measure.restrict_le_self) hb
    intro ε hε
    obtain ⟨K, hK, hKΩ, hsmall⟩ := compact_level_ball hΩ hu hε
    refine ⟨K, hK, hKΩ, fun x hx => ?_⟩
    exact (zero_sub ε).trans_le (abs_le.mp (hsmall x hx)).1
  obtain ⟨x, hx, hne⟩ := hne
  exact hne ((hnpu x hx).antisymm (hnn x hx))

end CriticalMT
