import PDEWeak.Parabolic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Determinant bounds and the boundary gradient

At each positive time with zero lateral values, strictly enclosing the
determinant between two positive constants gives quadratic barriers.
Testing the derivative on inward chords bounds the full boundary gradient
as well as the outward normal derivative. All derivatives at the sphere
are taken within the closed ball.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000

open Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff RealInnerProductSpace
open KEBall.BedfordTaylor (isSmoothPshOn_of_coordinateHessian)
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere

namespace PDEWeak

variable {n : ℕ} {w : ComplexModel n → ℝ} {a A : ℝ}

/-- Strict comparison for two smooth spatial slices on the unit ball. -/
theorem do_strict_comparison (hn : 0 < n) {u v : ComplexModel n → ℝ}
    (hu : ContDiffOn ℝ ∞ u (closedBall (0 : ComplexModel n) 1))
    (hv : ContDiffOn ℝ ∞ v (closedBall (0 : ComplexModel n) 1))
    (hb : ∀ x ∈ sphere (0 : ComplexModel n) 1, u x ≤ v x)
    (hpu : ∀ x ∈ ball (0 : ComplexModel n) 1, (complexHessian u x).PosDef)
    (hpv : ∀ x ∈ ball (0 : ComplexModel n) 1, (complexHessian v x).PosDef)
    (he : ∀ x ∈ ball (0 : ComplexModel n) 1,
      (complexHessian v x).det.re < (complexHessian u x).det.re) :
    ∀ x ∈ closedBall (0 : ComplexModel n) 1, u x ≤ v x := by
  intro z hz
  by_contra! h
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall _ _).exists_isMaxOn ⟨z,hz⟩
    (hu.continuousOn.sub hv.continuousOn)
  have hxpos : 0 < u x - v x := (sub_pos.mpr h).trans_le (hm hz)
  have hxb : x ∈ ball (0 : ComplexModel n) 1 := by
    apply mem_ball.mpr
    exact lt_of_le_of_ne (mem_closedBall.mp hx)
      (fun heq => hxpos.not_ge (sub_nonpos.mpr (hb x (mem_sphere.mpr heq))))
  have hmax : IsLocalMax (fun y => u y - v y) x :=
    hm.isLocalMax (closedBall_mem_nhds_of_mem hxb)
  let Ω : Opens (ComplexModel n) := ⟨ball 0 1, isOpen_ball⟩
  have hs : IsSmoothPshOn Ω u := isSmoothPshOn_of_coordinateHessian
    (hu.mono ball_subset_closedBall) (fun y hy => (hpu y hy).posSemidef)
  have h₂ : (2 : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  have hu₂ := (hu.contDiffAt (closedBall_mem_nhds_of_mem hxb)).of_le h₂
  have hv₂ := (hv.contDiffAt (closedBall_mem_nhds_of_mem hxb)).of_le h₂
  have hf : ContinuousAt (fun y => (complexHessian u y).det.re) x :=
    Complex.continuous_re.continuousAt.comp
      (continuous_id.matrix_det.continuousAt.comp (InteriorCMA.hessian_continuous_at hu₂))
  exact (he x hxb).not_ge ((BTSolution.of_smooth hs).det_at_max hn hs.1.continuousOn
    hxb hf hv₂ (hpv x hxb) hmax)

/-- Bounds by quadratic barriers at positive times, in coordinate determinant units. -/
theorem do_quadratic_bounds (hn : 0 < n)
    (hw : ContDiffOn ℝ ∞ w (closedBall (0 : ComplexModel n) 1))
    (hb : EqOn w 0 (sphere (0 : ComplexModel n) 1))
    (hp : ∀ x ∈ ball (0 : ComplexModel n) 1, (complexHessian w x).PosDef)
    (ha : 0 < a) (hA : 0 < A)
    (he : ∀ x ∈ ball (0 : ComplexModel n) 1,
      a^n < (complexHessian w x).det.re ∧ (complexHessian w x).det.re < A^n) :
    ∀ x ∈ closedBall (0 : ComplexModel n) 1,
      A*(‖x‖^2-1) ≤ w x ∧ w x ≤ a*(‖x‖^2-1) := by
  let ρ (x : ComplexModel n) := ‖x‖ ^ 2 - 1
  let q (b : ℝ) := b • ρ
  have hρ : ContDiff ℝ ∞ ρ := (contDiff_norm_sq ℝ).sub contDiff_const
  have hq (b : ℝ) : ContDiff ℝ ∞ (q b) := hρ.const_smul b
  have hH (b : ℝ) (x : ComplexModel n) :
      complexHessian (q b) x = (b : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    have hρ2 : ContDiffAt ℝ 2 ρ x :=
      hρ.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
    have heq : ρ = (fun z : ComplexModel n => ‖z‖ ^ 2) + fun _ => (-1 : ℝ) :=
      funext fun _ => sub_eq_add_neg _ _
    unfold q
    rw [complexHessian_smul hρ2, heq, complexHessian_add (contDiff_norm_sq ℝ).contDiffAt
      contDiffAt_const, complexHessian_const, add_zero, complexHessian_norm_sq]
  have hpos {b : ℝ} (hb' : 0 < b) (x : ComplexModel n) (_ : x ∈ ball 0 1) :
      (complexHessian (q b) x).PosDef := by
    rw [hH]
    exact Matrix.PosDef.one.smul (show (0 : ℂ) < b by exact_mod_cast hb')
  have hdet (b : ℝ) (x : ComplexModel n) : (complexHessian (q b) x).det.re = b^n := by
    rw [hH, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hbd (b : ℝ) (x : ComplexModel n) (hx : x ∈ sphere 0 1) : q b x = w x := by
    simp [q, ρ, hb hx, mem_sphere_zero_iff_norm.mp hx]
  intro x hx
  constructor
  · exact do_strict_comparison hn (hq A).contDiffOn hw (fun y hy => (hbd A y hy).le)
      (hpos hA) hp (fun y hy => (he y hy).2.trans_eq (hdet A y).symm) x hx
  · exact do_strict_comparison hn hw (hq a).contDiffOn (fun y hy => (hbd a y hy).ge)
      hp (hpos ha) (fun y hy => (hdet a y).trans_lt (he y hy).1) x hx

private theorem do_sphere_value
    (hq : ∀ x ∈ closedBall (0 : ComplexModel n) 1, A*(‖x‖^2-1) ≤ w x ∧ w x ≤ a*(‖x‖^2-1))
    (x : ComplexModel n) (hx : x ∈ sphere 0 1) : w x = 0 := by
  have h := hq x (sphere_subset_closedBall hx)
  simp only [mem_sphere_zero_iff_norm.mp hx, one_pow, sub_self, mul_zero] at h
  exact le_antisymm h.2 h.1

/-- The outward normal derivative lies between twice the barrier slopes. -/
theorem do_normal_bounds
    (hw : ContDiffOn ℝ ∞ w (closedBall (0 : ComplexModel n) 1))
    (hq : ∀ x ∈ closedBall (0 : ComplexModel n) 1, A*(‖x‖^2-1) ≤ w x ∧ w x ≤ a*(‖x‖^2-1))
    (x : ComplexModel n) (hx : x ∈ sphere 0 1) :
    2*a ≤ fderivWithin ℝ w (closedBall (0 : ComplexModel n) 1) x x ∧
      fderivWithin ℝ w (closedBall (0 : ComplexModel n) 1) x x ≤ 2*A := by
  let K := closedBall (0 : ComplexModel n) 1
  let F (b : ℝ) (y : ComplexModel n) := w y - b * (‖y‖^2 - 1)
  let L := fderivWithin ℝ w K x
  have hxK : x ∈ K := sphere_subset_closedBall hx
  have hzero (b : ℝ) : F b x = 0 := by
    simp [F, do_sphere_value hq x hx, mem_sphere_zero_iff_norm.mp hx]
  have hmax : IsLocalMaxOn (F a) K x := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [hzero]
    exact sub_nonpos.mpr (hq y hy).2
  have hmin : IsLocalMinOn (F A) K x := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [hzero]
    exact sub_nonneg.mpr (hq y hy).1
  have hD : HasFDerivWithinAt w L K x :=
    (hw.differentiableOn (by simp) x hxK).hasFDerivWithinAt
  have hF (b : ℝ) : HasFDerivWithinAt (F b) (L - b • (2 • innerSL ℝ x)) K x :=
    hD.sub ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1).const_smul b).hasFDerivWithinAt)
  have ht : -x ∈ posTangentConeAt K x := by
    have h0 : (0 : ComplexModel n) ∈ K := mem_closedBall_self zero_le_one
    simpa only [zero_sub] using sub_mem_posTangentConeAt_of_segment_subset
      ((convex_closedBall (0 : ComplexModel n) 1).segment_subset hxK h0)
  have hlo := hmax.hasFDerivWithinAt_nonpos (hF a) ht
  have hhi := hmin.hasFDerivWithinAt_nonneg (hF A) ht
  simp only [map_neg, sub_apply, smul_apply, add_apply,
    innerSL_apply_apply, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hx,
    one_pow, two_smul, smul_eq_mul] at hlo hhi
  change 2*a ≤ L x ∧ L x ≤ 2*A
  constructor <;> linarith

/-- The boundary maximum supports the differential along every inward chord.
Applying this to opposite unit vectors gives the full operator norm bound. -/
theorem do_boundary_gradient
    (hw : ContDiffOn ℝ ∞ w (closedBall (0 : ComplexModel n) 1))
    (ha : 0 < a) (hA : 0 < A)
    (hq : ∀ x ∈ closedBall (0 : ComplexModel n) 1, A*(‖x‖^2-1) ≤ w x ∧ w x ≤ a*(‖x‖^2-1))
    (x : ComplexModel n) (hx : x ∈ sphere 0 1) :
    ‖fderivWithin ℝ w (closedBall (0 : ComplexModel n) 1) x‖ ≤ 2*A := by
  let K := closedBall (0 : ComplexModel n) 1
  let L := fderivWithin ℝ w K x
  have hmax : IsLocalMaxOn w K x := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [do_sphere_value hq x hx]
    apply (hq y hy).2.trans
    apply mul_nonpos_of_nonneg_of_nonpos ha.le
    have hyn := mem_closedBall_zero_iff.mp hy
    nlinarith [norm_nonneg y]
  have hle (y : ComplexModel n) (hy : ‖y‖ = 1) : L y ≤ 2*A := by
    have hyK : y ∈ K := mem_closedBall_zero_iff.mpr hy.le
    have ht : y - x ∈ posTangentConeAt K x := sub_mem_posTangentConeAt_of_segment_subset
      ((convex_closedBall (0 : ComplexModel n) 1).segment_subset (sphere_subset_closedBall hx) hyK)
    have hl : L (y - x) ≤ 0 := hmax.fderivWithin_nonpos ht
    rw [map_sub] at hl
    exact (sub_nonpos.mp hl).trans (do_normal_bounds hw hq x hx).2
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro y hy
  rw [Real.norm_eq_abs]
  have hm := hle (-y) ((norm_neg _).trans hy)
  rw [map_neg] at hm
  exact abs_le.mpr ⟨neg_le.mp hm, hle y hy⟩

end PDEWeak
