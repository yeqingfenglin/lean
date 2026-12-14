import KahlerRigidity.CheegerColding.MovingCenter
import KahlerRigidity.Normalized

/-!
# Finite dimensionality before passing to a limit

A fixed finite net of the unit ball detects every function of the
prescribed growth order. The proof does not assume finite dimensionality
or use the natural-valued finrank of the growth space.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open Metric

variable {X : Type*} [MetricSpace X] [ProperSpace X] {A : Subalgebra ℂ (X → ℂ)}

/-- Evaluate a growth function on the selected nodes. -/
def evaluationOn (A : Subalgebra ℂ (X → ℂ)) (p : X) (d : ℕ) (s : Set X) :
    growthSpace A p d →ₗ[ℂ] (s → ℂ) where
  toFun f x := f.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A finite net detects the maximum after division by a nonzero value
of maximal modulus. Its mesh is independent of the function. -/
theorem exists_injective_evaluation (hc : UniformGradient A) (h : ∀ x, ThreeCircle x A)
    (hcont : ∀ g ∈ A, Continuous g) (p : X) (d : ℕ) :
    ∃ s ⊆ closedBall p 1, s.Finite ∧ Function.Injective (evaluationOn A p d s) := by
  obtain ⟨δ, hδ, hmod⟩ := hc.normalized h p d (R := 1) le_rfl 1 zero_lt_one
  obtain ⟨s, hs, hfin, hcov⟩ := (isCompact_closedBall p 1).finite_cover_balls hδ
  refine ⟨s, hs, hfin, (injective_iff_map_eq_zero _).mpr ?_⟩
  intro f he
  apply Subtype.ext
  change f.val = 0
  by_contra hne
  obtain ⟨w, hw, hw'⟩ := (h p).detects zero_lt_one f.property hne
  have hw₀ : w ∈ closedBall p 1 := by rwa [mem_closedBall, dist_comm]
  obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall p 1).exists_isMaxOn ⟨w, hw₀⟩
    (hcont f.val f.property.1).norm.continuousOn
  have hp : 0 < ‖f.val z‖ := (norm_pos_iff.mpr hw').trans_le (hmax hw₀)
  let u := (f.val z)⁻¹ • f.val
  have hu : u ∈ growthSpace A p d := Submodule.smul_mem _ _ f.property
  have hbound (x : X) (hx : dist p x ≤ 1) : ‖u x‖ ≤ 1 := by
    have hx' : x ∈ closedBall p 1 := by rwa [mem_closedBall, dist_comm]
    rw [show u x = (f.val z)⁻¹ • f.val x from rfl, norm_smul, norm_inv]
    exact (inv_mul_le_iff₀ hp).mpr (by rw [mul_one]; exact hmax hx')
  obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (hcov hz)
  have hv := hmod p 1 zero_lt_one u hu hbound z x
    (by rw [one_mul, dist_comm]; exact hz)
    (by rw [one_mul, dist_comm]; exact hs hx)
    (by rw [one_mul]; exact hzx)
  have hz₁ : u z = 1 := inv_mul_cancel₀ (norm_pos_iff.mp hp)
  have hx₀ : f.val x = 0 := congrFun he ⟨x, hx⟩
  have hx' : u x = 0 := by simp [u, hx₀]
  simp [hz₁, hx'] at hv

/-- Finite dimensionality follows by embedding into the functions on the net. -/
theorem finite_growth (hc : UniformGradient A) (h : ∀ x, ThreeCircle x A)
    (hcont : ∀ g ∈ A, Continuous g) (p : X) (d : ℕ) :
    FiniteDimensional ℂ (growthSpace A p d) := by
  obtain ⟨s, _, hfin, hi⟩ := exists_injective_evaluation hc h hcont p d
  let _ := hfin.fintype
  exact Module.Finite.of_injective (evaluationOn A p d s) hi

end KahlerRigidity.CheegerColding
