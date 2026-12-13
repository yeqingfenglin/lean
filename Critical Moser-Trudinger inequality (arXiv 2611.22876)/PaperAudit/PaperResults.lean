import Domain
import DefiningFunction
import Boundary
import ComplexDivergence
import DiscConsequences
import Moser
import MeanFieldAll
import PDEWeak.WeakRegularity
import CriticalMT.SublevelSharp
import CriticalMT.LogDomain
import CriticalMT.WeakUniqueness

/-!
# Weak mean field solutions in all positive dimensions

The elliptic regularity argument supplies the smooth representative needed
for classification. None of these results requires a parabolic existence
or smoothing hypothesis.
-/

set_option autoImplicit false
open CriticalMT KEBall KEBall.BedfordTaylor KEBall.MoserTrudinger PDEWeak Set
open PshLines.FirstPass (ComplexModel)

namespace PaperAudit

variable {n : ℕ} {Λ : ℝ}

theorem weak_classification_all (hn : 0 < n) : WeakClassification n := by
  apply (weakClassification_iff hn).mpr
  intro l u hu
  obtain ⟨v, hv, he, _⟩ := PDEWeak.weak_regular hn hu
  exact ⟨v, hv, he⟩

theorem weak_unique_all (hn : 0 < n) {u v : ComplexModel n → EReal}
    (hu : Weak.Solution Λ u) (hv : Weak.Solution Λ v) :
    EqOn u v (complexUnitBall n) :=
  (weak_classification_all hn).unique hu hv

theorem bounded_unique_all (hn : 0 < n) {u v : ComplexModel n → ℝ}
    (hu : BoundedSolution Λ u) (hv : BoundedSolution Λ v) :
    EqOn u v (complexUnitBall n) :=
  (weak_classification_all hn).bounded_unique hn hu hv

end PaperAudit
