import CriticalMT.TruncationContinuous
import KEBall.BedfordTaylorObstacleContact

/-!
# A relative obstacle between two sublevels

Interpolate between heights −s and 0 on the strip −t < u < −s.
Its envelope is continuous. The contact with the constant branch 0
has zero Monge–Ampère mass, so all the mass lies in a compact sublevel.
-/

set_option autoImplicit false

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace CriticalMT

open KEBall KEBall.BedfordTaylor KEBall.Cegrell
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocallyBoundedPshOn)

variable {n : ℕ} {u : ComplexModel n → ℝ}

theorem compact_sublevel_of_continuousOn (hu : IsE0 (complexUnitBall n) u)
    (hc : ContinuousOn u (complexUnitBall n)) {s : ℝ} (hs : 0 < s) :
    IsCompact {x ∈ complexUnitBall n | u x ≤ -s} := by
  let B := complexUnitBall n
  let U := (B : Set (ComplexModel n)).indicator u
  have he : {x ∈ B | u x ≤ -s} = {x | U x ≤ -s} := by
    ext x
    by_cases hx : x ∈ B
    · simp only [mem_ofPred_eq, hx, true_and, U, indicator_of_mem hx]
    · simp only [mem_ofPred_eq, hx, false_and, U, indicator_of_notMem hx,
        not_le.mpr (neg_lt_zero.mpr hs)]
  have hclosed : IsClosed {x ∈ B | u x ≤ -s} := by
    rw [he]
    exact isClosed_le (continuous_zeroExtension hu hc) continuous_const
  exact (isCompact_closure_complexUnitBall n).of_isClosed_subset hclosed
    (fun _ hx => subset_closure hx.1)

private theorem ae_neg_unitBall (hn : 0 < n) (hu : IsE0 (complexUnitBall n) u) :
    ∀ᵐ x ∂topMeasure hu.locallyBoundedPsh, x ∈ complexUnitBall n ∧ u x < 0 := by
  let B := complexUnitBall n
  let μ := topMeasure hu.locallyBoundedPsh
  let Z := {x ∈ B | u x = 0}
  have hneg := hu.nonpositive_unitBall hn
  have hzero : μ Z = 0 := by
    have h : μ.restrict Z ≤ topMeasure (locallyBoundedPsh_const (Ω := B) 0) :=
      (topMeasure_restrict_contact_le hu.locallyBoundedPsh
        (locallyBoundedPsh_const 0) hneg).trans Measure.restrict_le_self
    rw [topMeasure_const hn] at h
    exact Measure.restrict_eq_zero.mp (le_antisymm h bot_le)
  have hdom : ∀ᵐ x ∂μ, x ∈ B := ae_iff.mpr (topMeasure_compl hu.locallyBoundedPsh)
  have hae : ∀ᵐ x ∂μ, x ∉ Z := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hzero
  filter_upwards [hdom, hae] with x hx hx'
  exact ⟨hx, lt_of_le_of_ne (hneg x hx) (fun h => hx' ⟨hx, h⟩)⟩

set_option maxHeartbeats 500000 in
/-- A continuous bounded relative potential whose Monge–Ampère measure
is carried by the compact set where u is at most −s. -/
theorem exists_relative_obstacle (hn : 0 < n) (hu : IsE0 (complexUnitBall n) u)
    (hc : ContinuousOn u (complexUnitBall n)) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ p : ComplexModel n → ℝ, ∃ hp : IsE0 (complexUnitBall n) p,
      ContinuousOn p (complexUnitBall n) ∧
      (∀ x ∈ complexUnitBall n, u x ≤ p x) ∧
      (∀ x ∈ complexUnitBall n, u x ≤ -t → p x ≤ -s) ∧
      (∀ᵐ x ∂topMeasure hp.locallyBoundedPsh, x ∈ complexUnitBall n ∧ u x ≤ -s) ∧
      IsCompact {x ∈ complexUnitBall n | u x ≤ -s} ∧
      (∀ x ∈ complexUnitBall n, -s ≤ p x) := by
  let B := complexUnitBall n
  let U := (B : Set (ComplexModel n)).indicator u
  let c := s / (t - s)
  let f := fun x => min 0 (max (-s) (c * (U x + s)))
  have hc0 : 0 < c := div_pos hs (sub_pos.mpr hst)
  have hct : c * (t - s) = s := div_mul_cancel₀ _ (sub_pos.mpr hst).ne'
  have hU : Continuous U := continuous_zeroExtension hu hc
  have hf : Continuous f :=
    continuous_const.min (continuous_const.max (continuous_const.mul (hU.add continuous_const)))
  have hf0 (x) (_ : x ∈ B) : f x ≤ 0 := min_le_left _ _
  have hsf (x) (_ : x ∈ B) : -s ≤ f x :=
    le_min (neg_nonpos.mpr hs.le) (le_max_left _ _)
  have he (x) (hx : x ∈ B) : f x = min 0 (max (-s) (c * (u x + s))) := by
    simp only [f, U, indicator_of_mem hx]
  have htop (x) (hx : x ∈ B) (hx' : -s ≤ u x) : f x = 0 := by
    rw [he x hx]
    exact min_eq_left ((mul_nonneg hc0.le (show 0 ≤ u x + s by linarith)).trans (le_max_right _ _))
  have huf (x) (hx : x ∈ B) : u x ≤ f x := by
    rcases le_total (u x) (-s) with h | h
    · exact h.trans (hsf x hx)
    · rw [htop x hx h]
      exact hu.nonpositive_unitBall hn x hx
  obtain ⟨p, hp, hpf, hgreat⟩ := exists_envelope hf hf0
  obtain ⟨hpc, hoff⟩ := continuous_envelope_contact hn hf hf0 hp hpf hgreat
  have hup := hgreat _ hu.locallyBoundedPsh huf
  have hpE0 := hu.of_ge hn hp (fun x hx => (hpf x hx).trans (hf0 x hx)) hup
  refine ⟨p, hpE0, hpc, hup, ?_, ?_, compact_sublevel_of_continuousOn hu hc hs,
    hgreat _ (locallyBoundedPsh_const (-s)) hsf⟩
  · intro x hx hx'
    apply (hpf x hx).trans
    rw [he x hx]
    apply (min_le_right _ _).trans
    refine max_le le_rfl ?_
    have h := mul_le_mul_of_nonneg_left (show u x + s ≤ -(t - s) by linarith) hc0.le
    rwa [mul_neg, hct] at h
  · have hae : ∀ᵐ x ∂topMeasure hp, ¬(x ∈ B ∧ p x < f x) := by
      rw [ae_iff]
      simpa only [not_not] using hoff
    filter_upwards [hae, ae_neg_unitBall hn hpE0] with x hx hx'
    refine ⟨hx'.1, le_of_not_gt fun h => hx ⟨hx'.1, ?_⟩⟩
    rw [htop x hx'.1 h.le]
    exact hx'.2

end CriticalMT
