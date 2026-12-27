import PDEWeak.LLZHarmonicTaylor
import InteriorCMA.Extremum
import Mathlib.Topology.TietzeExtension

/-!
# Quantitative harmonic replacement on a ball

Continuous boundary data are approximated by entire harmonic functions.
A maximum principle with a quadratic barrier controls the error inside
the ball. No smoothness up to the boundary is required.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
open Metric Laplacian InnerProductSpace Set
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PDEWeak.LLZPoisson

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {o x : E} {R r A B M β : ℝ}
    {u v : E → ℝ}

omit [Nontrivial E] in
private theorem lap_sq (o x : E) :
    Δ (fun y => ‖y-o‖^2) x = 2 * Module.finrank ℝ E := by
  let H : Campanato.Hess E := (2 : ℝ) • innerSL ℝ
  have hs : ∀ a b, H a b = H b a := by
    intro a b
    change 2 * ⟪a,b⟫ = 2 * ⟪b,a⟫
    rw [real_inner_comm]
  have he : (fun y : E => ‖y-o‖^2) =
      fun y => Campanato.poly 0 0 H (y-o) := by
    funext y
    change ‖y-o‖^2 = 0 + 0 + 1/2 * (2 * ⟪y-o,y-o⟫)
    rw [real_inner_self_eq_norm_sq]
    ring
  rw [he, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply, Campanato.poly_hessian o _ _ H hs]
  have hq (z : E) : H z z = 2 * ‖z‖^2 := by
    change 2 * ⟪z,z⟫ = _
    rw [real_inner_self_eq_norm_sq]
  simp [hq, mul_comm]

omit [Nontrivial E] in
private theorem lap_nonpos_at_max (hu : ContDiffAt ℝ 2 u x) (hx : IsLocalMax u x) :
    Δ u x ≤ 0 := by
  have hh : 0 ≤ Δ (-u) x := by
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    apply Finset.sum_nonneg
    intro i _
    have h := InteriorCMA.second_nonneg_at_min hu.neg hx.neg (stdOrthonormalBasis ℝ E i)
    simpa only [iteratedFDeriv_two_apply, PshLines.realHessian_eq_fderiv,
      Matrix.cons_val_zero, Matrix.cons_val_one] using! h
  simpa only [laplacian_neg, Pi.neg_apply, neg_nonneg] using hh

private theorem barrier (hu : ContinuousOn u (closedBall o r))
    (hd : ∀ y ∈ ball o r, ContDiffAt ℝ 2 u y)
    (hA : 0 < A) (hΔ : ∀ y ∈ ball o r, -A ≤ Δ u y)
    (hb : ∀ y ∈ sphere o r, u y ≤ B) :
    ∀ y ∈ closedBall o r, u y ≤ B + A * r^2 := by
  intro z hz
  let q (y : E) := ‖y-o‖^2
  let w := u + A • q
  have hq : ContDiff ℝ 2 q := (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hw : ContinuousOn w (closedBall o r) := hu.add
    (continuous_const.smul hq.continuous).continuousOn
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall o r).exists_isMaxOn ⟨z,hz⟩ hw
  rcases (mem_closedBall.mp hx).eq_or_lt with he | hi
  · have hmx : u z + A * ‖z-o‖^2 ≤ u x + A * ‖x-o‖^2 := hm hz
    rw [← dist_eq_norm x o, he] at hmx
    exact (le_add_of_nonneg_right (mul_nonneg hA.le (sq_nonneg _))).trans
      (hmx.trans (add_le_add_left (hb x (mem_sphere.mpr he)) _))
  · have hxb := mem_ball.mpr hi
    have ha : ContDiffAt ℝ 2 (A • q) x := hq.contDiffAt.const_smul A
    have hwx : ContDiffAt ℝ 2 w x := (hd x hxb).add ha
    have hle := lap_nonpos_at_max hwx (hm.isLocalMax (closedBall_mem_nhds_of_mem hxb))
    unfold w at hle
    rw [(hd x hxb).laplacian_add ha, laplacian_smul A hq.contDiffAt,
      smul_eq_mul] at hle
    unfold q at hle
    rw [lap_sq] at hle
    have hN : (1:ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
    exfalso
    linarith only [hA, hΔ x hxb, hle, mul_le_mul_of_nonneg_left hN hA.le]


/-- Barrier comparison with any prescribed harmonic function. -/
theorem compare_harmonic (hu : ContinuousOn u (closedBall o r))
    (hd : ∀ y ∈ ball o r, ContDiffAt ℝ 2 u y)
    (hA : 0 < A) (hΔ : ∀ y ∈ ball o r, |Δ u y| ≤ A)
    (hv : ContDiff ℝ 2 v) (hV : ∀ y, Δ v y = 0)
    (hb : ∀ y ∈ sphere o r, |u y - v y| ≤ B) :
    ∀ y ∈ closedBall o r, |u y - v y| ≤ B + A * r^2 := by
  intro z hz
  apply abs_sub_le_iff.mpr
  constructor
  · refine barrier (hu.sub hv.continuous.continuousOn)
      (fun y hy => (hd y hy).sub hv.contDiffAt) hA ?_
      (fun y hy => (abs_sub_le_iff.mp (hb y hy)).1) z hz
    intro y hy
    rw [(hd y hy).laplacian_sub hv.contDiffAt, hV, sub_zero]
    exact (abs_le.mp (hΔ y hy)).1
  · refine barrier (hv.continuous.continuousOn.sub hu)
      (fun y hy => hv.contDiffAt.sub (hd y hy)) hA ?_
      (fun y hy => (abs_sub_le_iff.mp (hb y hy)).2) z hz
    intro y hy
    rw [hv.contDiffAt.laplacian_sub (hd y hy), hV, zero_sub, neg_le_neg_iff]
    exact (abs_le.mp (hΔ y hy)).2

variable [MeasurableSpace E] [BorelSpace E]

/-- A smooth harmonic approximation on a sphere with arbitrary centre. -/
theorem harmonic_boundary (hu : ContinuousOn u (closedBall o r))
    (hr : 0 < r) (hA : 0 < A) :
    ∃ v : E → ℝ, ContDiff ℝ ∞ v ∧ (∀ y, Δ v y = 0) ∧
      ∀ y ∈ sphere o r, |u y - v y| ≤ A := by
  obtain ⟨w, hw⟩ := ContinuousMap.exists_restrict_eq isClosed_closedBall
    ⟨_, continuousOn_iff_continuous_domRestrict.mp hu⟩
  have he (x : E) (hx : x ∈ closedBall o r) : w x = u x := DFunLike.congr_fun hw ⟨x,hx⟩
  obtain ⟨q,hq,hQ,hb⟩ := harmonic_approx_sphere_smooth
    (fun y : E => w (y+o)) (by fun_prop) hr hA
  let v (y : E) := q (y-o)
  have hv : ContDiff ℝ ∞ v := hq.comp (contDiff_id.sub contDiff_const)
  have hV (y : E) : Δ v y = 0 := by
    rw [← hQ (y-o), laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp only [v, iteratedFDeriv_comp_sub]
  have hbd (y : E) (hy : y ∈ sphere o r) : |u y - v y| ≤ A := by
    have h := hb (y-o) (by rw [mem_sphere_zero_iff_norm, ← dist_eq_norm]; exact hy)
    rw [sub_add_cancel, he y (sphere_subset_closedBall hy)] at h
    exact h
  exact ⟨v,hv,hV,hbd⟩

/-- Smooth entire replacement with error at most twice the Laplacian
bound times the radius squared. -/
theorem replacement (hu : ContinuousOn u (closedBall o r))
    (hd : ∀ y ∈ ball o r, ContDiffAt ℝ 2 u y)
    (hr : 0 < r) (hA : 0 < A) (hΔ : ∀ y ∈ ball o r, |Δ u y| ≤ A) :
    ∃ v : E → ℝ, ContDiff ℝ ∞ v ∧ (∀ y, Δ v y = 0) ∧
      ∀ y ∈ closedBall o r, |u y - v y| ≤ 2*A*r^2 := by
  obtain ⟨v,hv,hV,hbd⟩ := harmonic_boundary hu hr (by positivity : 0 < A*r^2)
  refine ⟨v,hv,hV,?_⟩
  intro y hy
  exact (compare_harmonic hu hd hA hΔ (contDiff_infty.mp hv 2) hV hbd y hy).trans_eq
    (by ring)

theorem replacement_holder (hu : ContinuousOn u (closedBall o R))
    (hd : ∀ y ∈ ball o R, ContDiffAt ℝ 2 u y)
    (hβ : 0 ≤ β) (hM : 0 < M) (hΔ : ∀ y ∈ ball o R, |Δ u y| ≤ M * dist y o ^ β)
    (hr : 0 < r) (hrR : r ≤ R) :
    ∃ v : E → ℝ, ContDiff ℝ ∞ v ∧ (∀ y, Δ v y = 0) ∧
      ∀ y ∈ closedBall o r, |u y - v y| ≤ 2*M*r^(2+β) := by
  have hh (y : E) (hy : y ∈ ball o r) : |Δ u y| ≤ M*r^β :=
    (hΔ y (ball_subset_ball hrR hy)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (mem_ball.mp hy).le hβ) hM.le)
  obtain ⟨v,hv,hV,hb⟩ := replacement (hu.mono (closedBall_subset_closedBall hrR))
    (fun y hy => hd y (ball_subset_ball hrR hy)) hr (by positivity) hh
  refine ⟨v,hv,hV,fun y hy => (hb y hy).trans_eq ?_⟩
  rw [Real.rpow_add hr, Real.rpow_two]
  ring

end PDEWeak.LLZPoisson
