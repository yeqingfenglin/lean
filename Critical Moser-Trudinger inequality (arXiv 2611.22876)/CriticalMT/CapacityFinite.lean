import KEBall.BedfordTaylorComparison
import KEBall.CegrellQuadratic
import KEBall.CegrellScaling
import KEBall.CegrellSubextensionComparison

/-!
# Finiteness of Bedford–Taylor capacity on compact subsets of the ball
-/

set_option autoImplicit false

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace CriticalMT

open KEBall.BedfordTaylor KEBall.Cegrell
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocallyBoundedPshOn)

/-- Relative capacity in the unit ball, with the KE-ball normalization. -/
noncomputable def ballCapacity {n : ℕ} (K : Set (ComplexModel n)) : ℝ≥0∞ :=
  ⨆ (v : ComplexModel n → ℝ) (hv : IsLocallyBoundedPshOn (complexUnitBall n) v)
      (_ : ∀ x ∈ complexUnitBall n, -1 ≤ v x ∧ v x ≤ 0), topMeasure hv K

theorem le_ballCapacity {n : ℕ} {K : Set (ComplexModel n)} {v : ComplexModel n → ℝ}
    (hv : IsLocallyBoundedPshOn (complexUnitBall n) v)
    (hb : ∀ x ∈ complexUnitBall n, -1 ≤ v x ∧ v x ≤ 0) :
    topMeasure hv K ≤ ballCapacity K := by
  unfold ballCapacity
  exact le_iSup_of_le v (le_iSup_of_le hv (le_iSup_of_le hb le_rfl))

/-- A single quadratic potential lies strictly below every admissible
test on K. Its total mass bounds the supremum by comparison. -/
theorem ballCapacity_lt_top {n : ℕ} (hn : 0 < n) {K : Set (ComplexModel n)}
    (hK : IsCompact K) (hKB : K ⊆ complexUnitBall n) : ballCapacity K < ⊤ := by
  let B := complexUnitBall n
  have hc : Continuous (fun x => -ballQuadratic n x) :=
    ((continuous_norm.pow 2).sub continuous_const).neg
  obtain ⟨η, hη, hηK⟩ := hK.exists_forall_le' hc.continuousOn
    (a := 0) (fun x hx => neg_pos.mpr (ballQuadratic_neg n (hKB hx)))
  let A := ((n : ℝ) + 1) / η
  have hA : 0 < A := div_pos (by positivity) hη
  have hAη : A * η = (n : ℝ) + 1 := div_mul_cancel₀ _ hη.ne'
  let u := fun x => A * ballQuadratic n x
  have hu : IsE0 B u := (ballQuadratic_isE0 n).const_mul hA
  have hlow (x) (hx : x ∈ K) : u x < -1 := by
    have h := mul_le_mul_of_nonneg_left (hηK x hx) hA.le
    rw [hAη, mul_neg] at h
    dsimp only [u]
    linarith only [h, Nat.cast_pos (α := ℝ) |>.mpr hn]
  refine lt_of_le_of_lt ?_ hu.finiteMass
  unfold ballCapacity
  refine iSup_le fun v => iSup_le fun hv => iSup_le fun hb => ?_
  have hsub : K ⊆ {x ∈ B | u x < v x} :=
    fun x hx => ⟨hKB hx, (hlow x hx).trans_le (hb x (hKB hx)).1⟩
  refine (measure_mono hsub).trans ((topMeasure_comparison hu.locallyBoundedPsh hv
    hu.finiteMass ?_).trans (measure_mono (subset_univ _)))
  intro ε hε
  obtain ⟨L, hL, hLB, hnear⟩ := hu.exists_compact_sublevel
    (isCompact_closure_complexUnitBall n) hε
  refine ⟨L, hL, hLB, fun x hx => ?_⟩
  linarith only [(hb x hx.1).2, hnear x hx]

end CriticalMT
