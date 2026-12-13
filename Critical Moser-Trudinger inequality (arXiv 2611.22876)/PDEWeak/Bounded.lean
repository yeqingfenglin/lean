import CriticalMT.WeakContinuity
import KEBall.BedfordTaylorSmoothCompatibility

/-!
# Bounded Bedford–Taylor solutions and finite-energy solutions

The local Bedford–Taylor relation includes plurisubharmonicity. The bounded
formulation prescribes the boundary limit and the equation directly. Total
mass finiteness follows from the density bound on the ball.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal Topology
open PshLines KEBall KEBall.BedfordTaylor KEBall.Cegrell CriticalMT
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocalBedfordTaylorMeasure)

namespace PDEWeak

variable {n : ℕ} {Λ : ℝ} {u : ComplexModel n → ℝ}

/-- The normalized equation for bounded real potentials in the local
Bedford–Taylor sense. Only values inside the open ball enter the definition. -/
structure BoundedSolution (Λ : ℝ) (u : ComplexModel n → ℝ) : Prop where
  positive : 0 < Λ
  bounded : ∃ M : ℝ, ∀ x ∈ complexUnitBall n, |u x| ≤ M
  boundary : ∀ z ∈ frontier (complexUnitBall n : Set (ComplexModel n)),
    Tendsto u (𝓝[complexUnitBall n] z) (𝓝 0)
  equation : IsLocalBedfordTaylorMeasure (complexUnitBall n) u
    (Weak.rhs (fun x => (u x : EReal))
      (Λ / (2 * Real.pi)^n / Weak.Z (fun x => (u x : EReal))))

theorem BoundedSolution.psh (h : BoundedSolution Λ u) :
    PlurisubharmonicOn (fun x => (u x : EReal)) (complexUnitBall n) :=
  h.equation.1.1

theorem BoundedSolution.topMeasure_eq (h : BoundedSolution Λ u) :
    topMeasure h.equation.1 = Weak.rhs (fun x => (u x : EReal))
      (Λ / (2 * Real.pi)^n / Weak.Z (fun x => (u x : EReal))) :=
  isLocalBedfordTaylorMeasure_unique (isLocalBedfordTaylorMeasure_top h.equation.1)
    h.equation

/-- The density is at most `c exp M` when `|u| ≤ M` and `c ≥ 0`. -/
theorem rhs_lt_top_of_bounded (hb : ∃ M : ℝ, ∀ x ∈ complexUnitBall n, |u x| ≤ M)
    (c : ℝ) : Weak.rhs (fun x => (u x : EReal)) c univ < ⊤ := by
  obtain ⟨M, hM⟩ := hb
  rw [Weak.rhs, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc
    _ ≤ ∫⁻ _ in (complexUnitBall n : Set (ComplexModel n)),
        ENNReal.ofReal c * ENNReal.ofReal (Real.exp M) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (complexUnitBall n).isOpen.measurableSet] with x hx
      rw [← EReal.coe_neg, EReal.exp_coe]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr ((neg_le_abs _).trans (hM x hx)))) _
    _ < ⊤ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) measure_ball_lt_top

theorem BoundedSolution.mem_E0 (h : BoundedSolution Λ u) :
    IsE0 (complexUnitBall n) u := by
  refine ⟨h.psh, h.bounded, h.boundary, ?_⟩
  change topMeasure h.equation.1 univ < ⊤
  rw [h.topMeasure_eq]
  exact rhs_lt_top_of_bounded h.bounded _

theorem BoundedSolution.toWeak (hn : 0 < n) (h : BoundedSolution Λ u) :
    Weak.Solution Λ (fun z => (u z : EReal)) := by
  refine ⟨h.positive, h.mem_E0.isE1, ?_⟩
  rw [domainMA_eq_topMeasure hn (r₀ := 1) (by exact Subset.rfl) h.mem_E0]
  exact h.topMeasure_eq

theorem BoundedSolution.ofWeak (hn : 0 < n)
    (h : Weak.Solution Λ (fun z => (u z : EReal))) : BoundedSolution Λ u := by
  have hu : IsE0 (complexUnitBall n) u := by
    simpa only [EReal.toReal_coe] using h.mem_E0 hn
  refine ⟨h.positive, hu.bounded, hu.boundary, ?_⟩
  rw [← h.equation]
  change IsLocalBedfordTaylorMeasure (complexUnitBall n) u (domainMA hu.isE1)
  rw [domainMA_eq_topMeasure hn (r₀ := 1) (by exact Subset.rfl) hu]
  exact isLocalBedfordTaylorMeasure_top hu.locallyBoundedPsh

/-- In positive dimension, the bounded Bedford–Taylor formulation is
equivalent to the normalized finite-energy equation for a real potential. -/
theorem boundedSolution_iff (hn : 0 < n) :
    BoundedSolution Λ u ↔ Weak.Solution Λ (fun z => (u z : EReal)) :=
  ⟨BoundedSolution.toWeak hn, BoundedSolution.ofWeak hn⟩

end PDEWeak
