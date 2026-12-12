import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith

/-!
# Boundary normalization in (1.4) of arXiv:2603.25511v2

In the printed formula the set of integration requires `u > 0`, while the
boundary supremum is allowed to be negative. The test below concerns that
precise formulation in the planar case. It does not address the estimate
for a normalized boundary supremum or a translated integration set.
-/

noncomputable section
namespace HessianEstimates.Boundary
open MeasureTheory Set Metric Laplacian
open scoped ContDiff

abbrev E := EuclideanSpace ℝ (Fin 2)
def disk := ball (0 : E) 1

/-- For `k = 1` we may take `Φ = exp` and `Λ = 1`. -/
theorem admissible_weight :
    (∀ t : ℝ, 0 < Real.exp t) ∧ StrictMono Real.exp ∧
    IntegrableOn (fun t : ℝ => (Real.exp t)⁻¹) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, (Real.exp t)⁻¹) = 1 := by
  refine ⟨Real.exp_pos, Real.exp_strictMono, ?_, ?_⟩
  · simpa only [Real.exp_neg] using integrableOn_exp_neg_Ioi 0
  · simpa only [Real.exp_neg] using integral_exp_neg_Ioi_zero

def gammaMinus (u : E → ℝ) := {x ∈ disk | 0 < u x ∧ 0 < Δ (-u) x}

/-- For any fixed weight the stated estimate fails for the family
`u(x) = -M ‖x‖²` on the unit disk, even though the test functions are smooth. -/
theorem no_unnormalized_bound (Φ : ℝ → ℝ) :
    ¬ ∃ c₁ c₂ : ℝ, ∀ u : E → ℝ, ContDiff ℝ ∞ u →
      sSup (u '' disk) ≤ sSup (u '' frontier disk) + c₁ +
        c₂ * ∫ x in gammaMinus u, Δ (-u) x * Φ (Real.log (Δ (-u) x)) := by
  rintro ⟨c₁, c₂, h⟩
  let M := |c₁| + 1
  have hm : 0 < M := by unfold M; positivity
  let u := fun x : E => -M * ‖x‖ ^ 2
  have hnon (x : E) : u x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hm.le) (sq_nonneg _)
  have hi : IsGreatest (u '' disk) 0 := by
    refine ⟨⟨0, mem_ball_self zero_lt_one, by simp [u]⟩, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact hnon x
  have hb : IsGreatest (u '' frontier disk) (-M) := by
    have hv (x : E) (hx : x ∈ frontier disk) : u x = -M := by
      have hn : ‖x‖ = 1 := by simpa [disk, frontier_ball, mem_sphere] using hx
      simp [u, hn]
    have he : (frontier disk).Nonempty := by
      rw [disk, frontier_ball _ one_ne_zero]
      exact NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨x, hx⟩ := he
    refine ⟨⟨x, hx, hv x hx⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (hv y hy).le
  have hg : gammaMinus u = ∅ :=
    Set.eq_empty_of_forall_notMem (fun x hx => (hnon x).not_gt hx.2.1)
  have hi' := h u (contDiff_const.mul (contDiff_id.norm_sq ℝ))
  rw [hi.csSup_eq, hb.csSup_eq, hg, setIntegral_empty, mul_zero, add_zero] at hi'
  unfold M at hi'
  linarith [le_abs_self c₁]

theorem exp_counterexample :
    ¬ ∃ c₁ c₂ : ℝ, ∀ u : E → ℝ, ContDiff ℝ ∞ u →
      sSup (u '' disk) ≤ sSup (u '' frontier disk) + c₁ +
        c₂ * ∫ x in gammaMinus u, Δ (-u) x * Real.exp (Real.log (Δ (-u) x)) :=
  no_unnormalized_bound Real.exp

end HessianEstimates.Boundary

