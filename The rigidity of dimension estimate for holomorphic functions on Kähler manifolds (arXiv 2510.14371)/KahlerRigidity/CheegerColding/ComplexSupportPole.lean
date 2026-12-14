/-
Copyright (c) 2026 The PoincareLib contributors.
Adapted from PoincareConjecture 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/Comparison/Hessian/{Inverse,Distance}.lean.
Here the norm squared is differentiated directly at the origin.
-/
import KahlerRigidity.LiuDistance

/-! # A smooth upper support for the squared distance at the pole -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter PoincareMT
open scoped Manifold ContDiff Topology Bundle
namespace KahlerRigidity.Liu.ParallelComplexStructure

open PoincareMT.RiemannianMetric PoincareMT.CoordinateExponential
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {n : ℕ} {M : Type*} [MetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : LeviCivitaData g}

set_option maxHeartbeats 1200000 in
/-- At the pole the squared norm of the inverse exponential map has
Hessian twice the metric, even without a curvature condition. -/
theorem squared_distance_support_pole (D : LeviCivitaData g)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal) (p : M) :
    ∃ (U : Set M) (F : M → ℝ), IsOpen U ∧ p ∈ U ∧
      ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ F U ∧ F p = 0 ∧
      (∀ y ∈ U, dist p y ^ 2 ≤ F y) ∧
      ∀ v : TangentSpace (𝓡 n) p, D.hessian F p v v = 2 * g.inner p v v := by
  obtain ⟨L, e, hL, he, he0, hed, hrad⟩ :=
    g.exists_orthonormal_radial_exponential_of_metricComplete hc p zero_lt_one
  have ho := he.contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  have hmetric := g.pullbackCoefficients_zero_of_orthonormal p ho he0 hed hL
  have hi := isInvertible_mfderiv_zero_of_chart_derivative
    (ho.mdifferentiableAt (by simp)) he0 hed
  obtain ⟨B, h0, hsub, heB, hB, hBi⟩ := exists_smooth_inverse_branch Metric.isOpen_ball he
    (Metric.mem_ball_self zero_lt_one) hi
  have hBp : B 0 = p := (heB h0).symm.trans he0
  have hpB : p ∈ B.target := hBp ▸ B.map_source h0
  have hs : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => ‖B.symm y‖ ^ 2) B.target := by
    have hnorm : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) := (contDiff_norm_sq ℝ).contMDiff
    exact hnorm.comp_contMDiffOn hBi
  refine ⟨B.target, _, B.open_target, hpB, hs, ?_, ?_, ?_⟩
  · simp [← hBp, B.left_inv h0]
  · intro y hy
    have hh := ((hrad _ (hsub (B.map_target hy))).2 1 (by simp)).2
    rw [one_smul, heB (B.map_target hy), B.right_inv hy, ENNReal.ofReal_one, mul_one] at hh
    apply pow_le_pow_left₀ dist_nonneg _ 2
    rw [hd]
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  have heq : e =ᶠ[𝓝 0] B := Filter.eventuallyEq_of_mem (B.open_source.mem_nhds h0) heB
  have hD : B.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨hB.mdifferentiableOn (by simp), hBi.mdifferentiableOn (by simp)⟩
  have hquad (w : EuclideanSpace ℝ (Fin n)) :
      D.hessian (fun y => ‖B.symm y‖ ^ 2) (B 0)
        (mfderiv (𝓡 n) (𝓡 n) B 0 w) (mfderiv (𝓡 n) (𝓡 n) B 0 w) =
      2 * g.pullbackCoefficients B 0 w w := by
    have hloc : ((fun y => ‖B.symm y‖ ^ 2) ∘ B) =ᶠ[𝓝 0]
        (fun y => ‖y‖ ^ 2) := by
      filter_upwards [B.open_source.mem_nhds h0] with y hy
      simp only [Function.comp_apply, B.left_inv hy]
    have hmet : g.pullbackCoefficients B 0 w w = inner ℝ w w := by
      rw [← hmetric]
      unfold pullbackCoefficients
      rw [heq.mfderiv_eq, heq.self_of_nhds]
    rw [D.hessian_in_smooth_local_parametrization B hB hBi h0
      (hs.contMDiffAt (B.open_target.mem_nhds (B.map_source h0))) w w,
      hloc.fderiv.fderiv_eq, hloc.fderiv_eq, hmet]
    have hsecond : fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2)) 0 =
        2 • innerSL ℝ := by
      rw [fderiv_norm_sq]
      simpa only [two_smul] using
        ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).hasFDerivAt.add
          (innerSL ℝ).hasFDerivAt).fderiv
    rw [hsecond, fderiv_norm_sq_apply]
    simp only [two_smul, add_apply, innerSL_apply_apply, inner_zero_left, add_zero, sub_zero,
      two_mul]
    rfl
  rw [← hBp]
  intro v
  obtain ⟨w, rfl⟩ := (hD.mfderiv h0).surjective v
  exact hquad w

end KahlerRigidity.Liu.ParallelComplexStructure
