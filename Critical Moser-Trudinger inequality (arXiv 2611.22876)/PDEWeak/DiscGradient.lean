import KEBall.DirichletSourceBoundaryQuotient
import KEBall.DirichletPoissonInterior
import KEBall.DirichletFirstJetBoundary

/-!
# Stability of first derivatives for the Poisson equation on the disc

A quadratic boundary barrier bounds the amplitude on a ball whose radius
is proportional to the distance from the circle. The local gradient estimate
then gives a global bound depending only on the Laplacian.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 900000

open Filter InnerProductSpace Metric Set KEBall
open scoped ContDiff Laplacian Topology

namespace PDEWeak

/-- The source barrier with the identity coefficient matrix. -/
private theorem disc_source_bound {u : E 1 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hz : ∀ x ∈ unitSphere 1, u x = 0) {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ x ∈ unitBall 1, ‖Δ u x‖ ≤ L) (x : E 1) (hx : x ∈ unitBall 1) :
    ‖u x‖ ≤ (L / 2) * (1 - ‖x‖) := by
  let A := fun _ : E 1 => ContinuousLinearMap.id ℝ (E 1)
  have hSym (y : E 1) (_hy : y ∈ unitBall 1) : (A y).toLinearMap.IsSymmetric :=
    fun _ _ => rfl
  have hEll (y : E 1) (_hy : y ∈ unitBall 1) (v : E 1) :
      (1 : ℝ) * ‖v‖ ^ 2 ≤ inner ℝ (A y v) v := by
    simp only [A, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul, le_refl]
  have hSrc (y : E 1) (hy : y ∈ unitBall 1) :
      |dirichletBilinearContraction (EuclideanSpace.basisFun (Fin (2 * 1)) ℝ)
        (A y) (realHessian u y)| ≤ L := by
    have heq : dirichletBilinearContraction (EuclideanSpace.basisFun (Fin (2 * 1)) ℝ)
        (A y) (realHessian u y) = Δ u y := by
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u
        (EuclideanSpace.basisFun (Fin (2 * 1)) ℝ)]
      simp only [dirichletBilinearContraction, iteratedFDeriv_two_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rfl
    rw [heq, ← Real.norm_eq_abs]
    exact hl y hy
  have hQ := abs_dirichlet_boundary_quotient_le_of_source (n := 1) zero_lt_one
    zero_lt_one hL hSym hEll ⟨univ, isOpen_univ, subset_univ _, hu.contDiffOn⟩ hz hSrc x hx
  have hρ := dirichletBoundaryDistanceProxy_pos hx
  rw [abs_div, abs_of_pos hρ, Nat.cast_one, mul_one, mul_one, ← Real.norm_eq_abs] at hQ
  exact ((div_le_iff₀ hρ).mp hQ).trans (mul_le_mul_of_nonneg_left
    (dirichletBoundaryDistanceProxy_bounds (ball_subset_closedBall hx)).2 (by positivity))

/-- Uniform stability, with no sign restriction on the Poisson source. -/
theorem disc_gradient_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : E 1 → ℝ), ContDiff ℝ ∞ u →
      (∀ x ∈ unitSphere 1, u x = 0) → ∀ L : ℝ, 0 ≤ L →
      (∀ x ∈ unitBall 1, ‖Δ u x‖ ≤ L) →
      ∀ x ∈ closedUnitBall 1, ‖fderiv ℝ u x‖ ≤ C * L := by
  obtain ⟨C, hC, hLocal⟩ := exists_local_poisson_gradient_constant (V := E 1)
  refine ⟨C * 3, by positivity, ?_⟩
  intro u hu hz L hL hl
  have hBound (x : E 1) (hx : x ∈ unitBall 1) : ‖fderiv ℝ u x‖ ≤ C * 3 * L := by
    have hxN : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    let R := (1 - ‖x‖) / 2
    have hR : 0 < R := by dsimp [R]; positivity
    have hR1 : R ≤ 1 := by dsimp [R]; linarith [norm_nonneg x]
    have hSub : closedBall x R ⊆ unitBall 1 := by
      intro y hy
      have hdist := mem_closedBall.mp hy
      rw [dist_eq_norm] at hdist
      apply mem_ball_zero_iff.mpr
      dsimp [R] at hdist
      linarith [norm_le_norm_sub_add y x]
    have hAmp (y : E 1) (hy : y ∈ closedBall x R) : ‖u y‖ ≤ 2 * R * L := by
      have hdist := mem_closedBall.mp hy
      rw [dist_comm, dist_eq_norm] at hdist
      have h : 1 - ‖y‖ ≤ 4 * R := by
        dsimp [R] at hdist ⊢
        linarith [norm_le_norm_sub_add x y]
      refine (disc_source_bound hu hz hL hl y (hSub hy)).trans ?_
      exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ L / 2)).trans_eq (by ring)
    refine (hLocal u hu x R (2 * R * L) L hR (by positivity) hL hAmp
      (fun y hy => hl y (hSub hy))).trans ?_
    rw [show 2 * R * L / R = 2 * L by field_simp, mul_assoc C 3 L]
    exact mul_le_mul_of_nonneg_left (by linarith [mul_le_of_le_one_left hL hR1]) hC.le
  have hClosed : IsClosed {x : E 1 | ‖fderiv ℝ u x‖ ≤ C * 3 * L} :=
    isClosed_le (hu.fderiv_right (m := ∞) (by simp)).continuous.norm continuous_const
  have hSub := closure_minimal (s := unitBall 1) (fun x hx => hBound x hx) hClosed
  rw [show closure (unitBall 1) = closedUnitBall 1 from closure_ball _ one_ne_zero] at hSub
  exact fun _ hx => hSub hx

/-- Convergence up to the circle follows already from uniform convergence
of the signed Laplacians and the common boundary condition. -/
theorem disc_one {u : ℕ → E 1 → ℝ} {w f : E 1 → ℝ}
    (hu : ∀ j, ContDiff ℝ ∞ (u j)) (hz : ∀ j x, x ∈ unitSphere 1 → u j x = 0)
    (hw : ContinuousOn w (closedUnitBall 1)) (_hf : ContinuousOn f (closedUnitBall 1))
    (hU : TendstoUniformlyOn u w atTop (closedUnitBall 1))
    (hF : TendstoUniformlyOn (fun j => Δ (u j)) f atTop (closedUnitBall 1)) :
    ContDiffOn ℝ 1 w (closedUnitBall 1) ∧
      TendstoUniformlyOn (fun j => fderiv ℝ (u j)) (fderivWithin ℝ w (closedUnitBall 1))
        atTop (closedUnitBall 1) := by
  obtain ⟨C, hC, hBound⟩ := disc_gradient_estimate
  have hc : UniformCauchySeqOn (fun j => fderiv ℝ (u j)) atTop (closedUnitBall 1) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    let L := (ε / 2) / C
    have hL : 0 < L := by dsimp [L]; positivity
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hF.uniformCauchySeqOn _ hL
    refine ⟨N, ?_⟩
    intro j hj k hk x hx
    have hu2 (i : ℕ) (y : E 1) : ContDiffAt ℝ 2 (u i) y :=
      (hu i).contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
    have hl (y : E 1) (hy : y ∈ unitBall 1) : ‖Δ (u j - u k) y‖ ≤ L := by
      rw [(hu2 j y).laplacian_sub (hu2 k y), ← dist_eq_norm]
      exact (hN j hj k hk y (ball_subset_closedBall hy)).le
    have h := hBound (u j - u k) ((hu j).sub (hu k))
      (fun y hy => by simp only [Pi.sub_apply, hz j y hy, hz k y hy, sub_self]) L hL.le hl x hx
    rw [fderiv_sub ((hu j).differentiable (by simp) x) ((hu k).differentiable (by simp) x),
      ← dist_eq_norm, show C * L = ε / 2 from mul_div_cancel₀ _ hC.ne'] at h
    exact h.trans_lt (half_lt_self hε)
  have hpoint (x : E 1) :
      ∃ D : E 1 →L[ℝ] ℝ, x ∈ closedUnitBall 1 → Tendsto (fun j => fderiv ℝ (u j) x) atTop (𝓝 D) := by
    by_cases hx : x ∈ closedUnitBall 1
    · obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (hc.cauchySeq hx)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose D hD using hpoint
  have hDU := hc.tendstoUniformlyOn_of_tendsto hD
  have hDc : ContinuousOn D (closedUnitBall 1) :=
    hDU.continuousOn (Eventually.of_forall fun j =>
      ((hu j).fderiv_right (m := ∞) (by simp)).continuous.continuousOn).frequently
  have hint (x : E 1) (hx : x ∈ unitBall 1) : HasFDerivAt w (D x) x :=
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (hDU.mono ball_subset_closedBall)
      (fun j y _ => ((hu j).differentiable (by simp) y).hasFDerivAt)
      (fun y hy => hU.tendsto_at (ball_subset_closedBall hy)) hx
  have hcl (x : E 1) (hx : x ∈ closedUnitBall 1) :=
    hasFDerivWithinAt_dirichlet_closedBall hw hDc hint hx
  have hs : UniqueDiffOn ℝ (closedUnitBall 1) :=
    uniqueDiffOn_convex (convex_closedBall (0 : E 1) 1)
      ⟨0, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ zero_lt_one)⟩
  refine ⟨?_, hDU.congr_right fun x hx => ((hcl x hx).fderivWithin (hs x hx)).symm⟩
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0) hs).mpr
  exact ⟨by simp, D, contDiffOn_zero.mpr hDc, hcl⟩

end PDEWeak
