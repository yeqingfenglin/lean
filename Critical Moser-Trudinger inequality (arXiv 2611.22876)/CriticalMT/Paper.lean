import CriticalMT.Domain
import CriticalMT.Dilation
import CriticalMT.Euclidean
import CriticalMT.Nonzero

/-! # The original normalization and the smooth zero-boundary class -/

set_option autoImplicit false
open MeasureTheory Metric Set TopologicalSpace KEBall KEBall.BedfordTaylor KEBall.Cegrell
open PshLines
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (isSmoothPshOn_of_psh)
open scoped ENNReal ContDiff

namespace CriticalMT

variable {n : ℕ} {Ω W : Opens (ComplexModel n)} {R : ℝ} {u : ComplexModel n → ℝ}

/-- Smooth on a neighborhood of the closure, PSH inside, and zero
on the boundary. No smoothness of the boundary is required. -/
theorem smooth_memE0 (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (hW : closure (Ω : Set (ComplexModel n)) ⊆ W) (hs : ContDiffOn ℝ ∞ u W)
    (hpsh : PlurisubharmonicOn (fun z => (u z : EReal)) Ω)
    (hz : EqOn u 0 (frontier (Ω : Set (ComplexModel n)))) : IsE0 Ω u :=
  isE0_of_smoothOn_closure
    ((isCompact_closedBall (0 : ComplexModel n) R).of_isClosed_subset isClosed_closure
      (closure_minimal (hΩ.trans ball_subset_closedBall) isClosed_closedBall)) hW
    (isSmoothPshOn_of_psh (hs.mono (subset_closure.trans hW)) hpsh) hs hz

/-- Transfer of the unit-energy estimate, including the dimensional
factor from Euclidean volume and the nonzero hypothesis of the paper. -/
theorem paper_of_ball (hn : 0 < n) {C : ℝ}
    (hball : ∀ {v : ComplexModel n → EReal} (hv : IsE1 (complexUnitBall n) v), energy hv ≤ 1 →
      criticalIntegral (n:ℝ) v ≤ ENNReal.ofReal C)
    (hR : 0 < R) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (hu : IsE0 Ω u) (hne : ∃ z ∈ Ω, u z ≠ 0) :
    (∫⁻ z in (Ω : Set (ComplexModel n)),
      ENNReal.ofReal (Real.exp (paperAlpha n *
        |u z / paperNorm n (boundedEnergy hu)| ^ (((n:ℝ)+1)/n))) ∂volume) ≤
      volume (ball (0 : ComplexModel n) R) * ENNReal.ofReal C := by
  have hpos := energy_pos_of_nonzero hn hΩ hu hne
  have h := normalized_domainIntegral_le_of_subset_ball' hn
    (fun {_} hU {_} hv he => domain_of_ball hn hball hU hv he) hR hΩ hu hpos
  exact euclidean_bound hn hR h

end CriticalMT
