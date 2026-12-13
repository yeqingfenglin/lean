import CriticalMT.GibbsTail
import KEBall.CegrellDirichletBarrier

/-!
# A strict quadratic barrier for a bounded weak potential

On the complex unit ball the density of the top measure of a positive
multiple of the standard quadratic equals n! / πⁿ times the nth power
of that multiple. The choice below leaves at least one unit of density
above the Gibbs right-hand side.
-/

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal
open KEBall KEBall.BedfordTaylor KEBall.Cegrell
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace CriticalMT.Weak

theorem barrier_exists {n : ℕ} (hn : 0 < n) {u : ComplexModel n → EReal}
    (hu : IsE1 (complexUnitBall n) u) {c M : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ complexUnitBall n, ((-M : ℝ) : EReal) ≤ u x ∧ u x ≤ 0) :
    ∃ A : ℝ, ∃ hA : 0 < A,
      rhs u c + volume.restrict (complexUnitBall n : Set (ComplexModel n)) ≤
        topMeasure ((ballQuadratic_isE0 n).const_mul hA).locallyBoundedPsh := by
  let W := (n.factorial : ℝ) / Real.pi ^ n
  have hW : 0 < W := by unfold W; positivity
  let A := max 1 ((c * Real.exp M + 1) / W)
  have hA : 1 ≤ A := le_max_left _ _
  have hA' := one_pos.trans_le hA
  have hdom : c * Real.exp M + 1 ≤ W * A ^ n := by
    rw [mul_comm W, ← div_le_iff₀ hW]
    exact (le_max_right _ _).trans (le_self_pow₀ hA hn.ne')
  let μ := volume.restrict (complexUnitBall n : Set (ComplexModel n))
  let F := fun x => ENNReal.ofReal c * EReal.exp (-u x)
  have hμ : μ.withDensity (fun _ => (1:ℝ≥0∞)) = μ := by rw [withDensity_const, one_smul]
  refine ⟨A,hA',?_⟩
  rw [topMeasure_const_mul_ballQuadratic hA', ← withDensity_const]
  change μ.withDensity F + μ ≤ μ.withDensity (fun _ => ENNReal.ofReal (W * A^n))
  have he : μ.withDensity (F + fun _ => (1:ℝ≥0∞)) = μ.withDensity F + μ := by
    rw [withDensity_add_right F measurable_const, hμ]
  rw [← he]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem (complexUnitBall n).isOpen.measurableSet] with x hx
  have hx₀ : u x ≠ ⊥ := ((EReal.bot_lt_coe _).trans_le (hb x hx).1).ne'
  have hx' := EReal.coe_toReal (hu.1 x hx).ne_top hx₀
  have hle : -(u x).toReal ≤ M := by
    have h := (hb x hx).1
    rw [← hx', EReal.coe_le_coe_iff] at h
    linarith
  change ENNReal.ofReal c * EReal.exp (-u x) + 1 ≤ ENNReal.ofReal (W * A^n)
  rw [← hx', ← EReal.coe_neg, EReal.exp_coe, ← ENNReal.ofReal_mul hc.le]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hdom)
  rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one]
  exact add_le_add (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hc.le)) le_rfl

end CriticalMT.Weak
