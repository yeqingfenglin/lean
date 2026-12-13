import WeakFinish
import PDEWeak.Ellipticity

/-! Propositions 3.3 and 3.4 on the disc, including the closed boundary. -/

set_option autoImplicit false
open KEBall KEBall.BedfordTaylor KEBall.MoserTrudinger CriticalMT
open PshLines.FirstPass (ComplexModel)
open Set PDEWeak

namespace PaperAudit
variable {Λ : ℝ}

theorem disc_weak_uniform_positivity {u : ComplexModel 1 → EReal} (hu : Weak.Solution Λ u) :
    ∃ v : E 1 → ℝ, MeanField.Solution Λ v ∧ EqOn u (realModelPotential v) (complexUnitBall 1) ∧
      ∃ l : ℝ, 0 < l ∧ ∀ x ∈ closedUnitBall 1, ∀ w : E 1,
        l * ‖w‖ ^ 2 ≤ realMetricForm v x w w := by
  obtain ⟨v,hv,he⟩ := disc_weak_regularity Λ u hu
  exact ⟨v,hv,he,uniform_metric_bound (by decide) hv⟩

theorem disc_bounded_regular {u : ComplexModel 1 → ℝ} (hu : BoundedSolution Λ u) :
    ∃ v : E 1 → ℝ, MeanField.Solution Λ v ∧
      EqOn u (fun x => v ((complexCoordinates 1).symm x)) (complexUnitBall 1) ∧
      ∃ l : ℝ, 0 < l ∧ ∀ x ∈ closedUnitBall 1, ∀ w : E 1,
        l * ‖w‖ ^ 2 ≤ realMetricForm v x w w := by
  obtain ⟨v,hv,he,hp⟩ := disc_weak_uniform_positivity (hu.toWeak (by decide))
  exact ⟨v,hv,fun _ hx => EReal.coe_injective (he hx),hp⟩

theorem disc_bounded_existence_iff :
    (∃ u : ComplexModel 1 → ℝ, BoundedSolution Λ u) ↔ 0 < Λ ∧ Λ < 4 * Real.pi := by
  constructor
  · rintro ⟨u,hu⟩
    exact disc_weak_existence_iff.mp ⟨_,hu.toWeak (by decide)⟩
  intro h
  obtain ⟨u,hu⟩ := disc_weak_existence_iff.mpr h
  obtain ⟨v,hv,_⟩ := disc_weak_regularity Λ u hu
  refine ⟨fun x => v ((complexCoordinates 1).symm x),BoundedSolution.ofWeak (by decide) ?_⟩
  exact Weak.Solution.of_smooth (by decide) hv

end PaperAudit

#print axioms PaperAudit.disc_weak_uniform_positivity
#print axioms PaperAudit.disc_bounded_regular
#print axioms PaperAudit.disc_bounded_existence_iff
