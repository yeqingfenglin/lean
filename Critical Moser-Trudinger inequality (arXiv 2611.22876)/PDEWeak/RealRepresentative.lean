import PDEWeak.Bounded

/-!
# The real representative of a finite-energy solution

The finite-energy equation excludes poles on the open ball. Its real
representative therefore gives the same partition function and the same
right-hand side, regardless of the values prescribed outside the ball.
-/

set_option autoImplicit false
open Filter MeasureTheory
open KEBall KEBall.BedfordTaylor CriticalMT
open PshLines.FirstPass (ComplexModel)

namespace PDEWeak

/-- Every finite-energy solution, initially allowed to take extended real
values, induces a bounded real solution with the original mass parameter. -/
theorem real_representative {n : ℕ} {u : ComplexModel n → EReal} {Λ : ℝ}
    (hn : 0 < n) (h : CriticalMT.Weak.Solution Λ u) :
    BoundedSolution Λ (fun z => (u z).toReal) := by
  have hu := h.mem_E0 hn
  have hreal := (Weak.real_valued hn h.mem (h.coeff_pos hn) h.equation).1
  have hw : (fun z => EReal.exp (-((u z).toReal : EReal))) =ᵐ[
      volume.restrict (complexUnitBall n : Set (ComplexModel n))]
      (fun z => EReal.exp (-u z)) := by
    filter_upwards [ae_restrict_mem (complexUnitBall n).isOpen.measurableSet] with z hz
    rw [hreal z hz]
  have hz : Weak.Z (fun z => ((u z).toReal : EReal)) = Weak.Z u :=
    congrArg ENNReal.toReal (lintegral_congr_ae hw)
  have hm (c : ℝ) : Weak.rhs (fun z => ((u z).toReal : EReal)) c = Weak.rhs u c := by
    apply withDensity_congr_ae
    filter_upwards [hw] with z he
    exact congrArg (ENNReal.ofReal c * ·) he
  refine ⟨h.positive, hu.bounded, hu.boundary, ?_⟩
  rw [hz, hm, ← h.equation, Weak.MA_eq_bounded hn h.mem (h.coeff_pos hn) h.equation]
  exact isLocalBedfordTaylorMeasure_top _

end PDEWeak
