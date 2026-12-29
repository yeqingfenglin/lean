/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0. See licenses/PoincareLib-LICENSE.txt
and licenses/PoincareLib-NOTICE.txt.
Adapted from PoincareConjecture revision 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/Distance/LocalApproximation.lean.
The approximation applies to arbitrary Lipschitz functions with
an arbitrarily small relative derivative loss.
-/
import PoincareLib.Geometry.Riemannian.Distance.LocalApproximation

/-! # Local smoothing with an arbitrarily small metric loss -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter PoincareMT PoincareMT.RiemannianMetric
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal

namespace CheegerColding

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T3Space M] [PreconnectedSpace M]

omit [T3Space M] [PreconnectedSpace M] in
theorem sharp_local_lipschitz_approx {c : ℝ≥0} (hc : 1 < (c : ℝ))
    (g : RiemannianMetric n M) {F : M → ℝ} {L : ℝ≥0}
    (hF : ∀ x y, dist (F x) (F y) ≤ L * (g.edist x y).toReal) (p : M) :
    ∃ U : Set M, U ∈ 𝓝 p ∧ ∀ ε : ℝ, 0 < ε → ∃ f : M → ℝ,
      (∀ x ∈ U, ContMDiffAt (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f x) ∧
      (∀ x ∈ U, |f x - F x| ≤ ε) ∧
      (∀ x ∈ U, ∀ v,
        |mvfderiv (𝓡 n) f x v| ≤ ((L : ℝ) * c * c) * g.tangentNorm x v) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let e := extChartAt (𝓡 n) p
  let A : TangentSpace (𝓡 n) p ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) p).continuousLinearEquivAt
      ℝ p (FiberBundle.mem_baseSet_trivializationAt' p)
  let : FiniteDimensional ℝ (TangentSpace (𝓡 n) p) :=
    FiniteDimensional.of_injective A.toLinearMap A.injective
  let ψ : M → TangentSpace (𝓡 n) p := A.symm ∘ e
  let Φ : TangentSpace (𝓡 n) p → M := e.symm ∘ A
  have hψ (y : M) (hy : y ∈ e.source) :
      ContMDiffAt (𝓡 n) (𝓘(ℝ, TangentSpace (𝓡 n) p)) ∞ ψ y := by
    exact A.symm.contDiff.contMDiff.contMDiffAt.comp y
      (contMDiffAt_extChartAt' (by simpa [e] using hy))
  have hΦ (z : TangentSpace (𝓡 n) p) (hz : A z ∈ e.target) :
      ContMDiffAt (𝓘(ℝ, TangentSpace (𝓡 n) p)) (𝓡 n) ∞ Φ z := by
    have hi : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e.symm (A z) := by
      simpa only [modelWithCornersSelf_coe, Set.range_id, contMDiffWithinAt_univ] using
        contMDiffWithinAt_extChartAt_symm_range (n := ∞) p hz
    exact hi.comp z A.contDiff.contMDiff.contMDiffAt
  have hleft (y : M) (hy : y ∈ e.source) : Φ (ψ y) = y := by
    simp only [Φ, ψ, Function.comp_apply, A.apply_symm_apply, e.left_inv hy]
  have hright (z : TangentSpace (𝓡 n) p) (hz : A z ∈ e.target) : ψ (Φ z) = z := by
    simp only [Φ, ψ, Function.comp_apply, e.right_inv hz, A.symm_apply_apply]
  have hforward : ∀ᶠ y in 𝓝 p,
      ‖A.symm.toContinuousLinearMap ∘L
        mfderiv (𝓡 n) (𝓡 n) e y‖ < (c:ℝ) := by
    simpa only [A, Bundle.Trivialization.symm_continuousLinearEquivAt_eq'] using
      eventually_metric_extChart_deriv_bound (I := 𝓡 n) p hc
  have hreverse : ∀ᶠ y in 𝓝 p,
      ‖mfderiv (𝓡 n) (𝓡 n) e.symm (e y) ∘L
        A.toContinuousLinearMap‖ < (c:ℝ) := by
    simpa only [A, Bundle.Trivialization.coe_continuousLinearEquivAt_eq',
      modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using
      eventually_metric_extChart_inverse_deriv_bound (I := 𝓡 n) p
        hc
  have hp : p ∈ e.source := mem_extChartAt_source p
  have hz₀ : A (ψ p) ∈ e.target := by
    simpa only [ψ, Function.comp_apply, A.apply_symm_apply] using e.map_source hp
  have htarget : e.target ∈ 𝓝 (e p) := by
    simpa only [modelWithCornersSelf_coe, Set.range_id, nhdsWithin_univ] using
      extChartAt_target_mem_nhdsWithin (I := 𝓡 n) p
  have htA : ∀ᶠ z in 𝓝 (ψ p), A z ∈ e.target := by
    apply A.continuous.continuousAt.eventually
    change e.target ∈ 𝓝 (A (ψ p))
    simpa only [ψ, Function.comp_apply, A.apply_symm_apply] using htarget
  have hb := (hΦ _ hz₀).continuousAt.eventually
    (show ∀ᶠ y in 𝓝 (Φ (ψ p)),
      ‖A.symm.toContinuousLinearMap ∘L mfderiv (𝓡 n) (𝓡 n) e y‖ < (c:ℝ) ∧
      ‖mfderiv (𝓡 n) (𝓡 n) e.symm (e y) ∘L A.toContinuousLinearMap‖ < (c:ℝ)
      from (hleft p hp).symm ▸ hforward.and hreverse)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (htA.and hb)
  have hdΦ (z : TangentSpace (𝓡 n) p) (hz : A z ∈ e.target) :
      mfderiv (𝓘(ℝ, TangentSpace (𝓡 n) p)) (𝓡 n) Φ z =
        mfderiv (𝓡 n) (𝓡 n) e.symm (A z) ∘L A.toContinuousLinearMap := by
    have hi : MDifferentiableAt (𝓡 n) (𝓡 n) e.symm (A z) := by
      simpa only [modelWithCornersSelf_coe, Set.range_id, mdifferentiableWithinAt_univ] using
        mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 n) hz
    rw [show Φ = e.symm ∘ A from rfl, mfderiv_comp z hi A.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, A.fderiv]
  have hboundΦ (z : TangentSpace (𝓡 n) p) (hz : z ∈ Metric.ball (ψ p) r) :
      ‖mfderiv (𝓘(ℝ, TangentSpace (𝓡 n) p)) (𝓡 n) Φ z‖ₑ ≤ c := by
    have hh := (hball hz).2.2
    have he : e (Φ z) = A z := e.right_inv (hball hz).1
    rw [he] at hh
    rw [hdΦ z (hball hz).1]
    rw [enorm_eq_nnnorm,ENNReal.coe_le_coe]
    exact hh.le
  let R : TangentSpace (𝓡 n) p → ℝ := fun z ↦ F (Φ z)
  have hR : LipschitzOnWith (L*c) R (Metric.ball (ψ p) r) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro z hz w hw
    have hh := Poincare.riemannianEDist_le_mul_edist_of_convex
      (convex_ball _ _) (fun q hq ↦ (hΦ q (hball hq).1).of_le (by simp))
      hboundΦ hz hw
    have hfinite : (c : ℝ≥0∞) * EDist.edist z w ≠ ⊤ := by finiteness
    have hreal := ENNReal.toReal_mono hfinite hh
    have hd : (g.edist (Φ z) (Φ w)).toReal ≤ (c:ℝ) * dist z w := by
      simpa only [RiemannianMetric.edist, ENNReal.toReal_mul, ENNReal.coe_toReal, edist_dist, ENNReal.toReal_ofReal (dist_nonneg)] using hreal
    rw [NNReal.coe_mul, mul_assoc]
    exact (hF (Φ z) (Φ w)).trans (mul_le_mul_of_nonneg_left hd L.coe_nonneg)
  obtain ⟨Rext, hRext, hReq⟩ := hR.extend_real
  let U := e.source ∩ ψ ⁻¹' Metric.ball (ψ p) r
  refine ⟨U, ?_, ?_⟩
  · exact inter_mem (by simpa only [e, extChartAt_source] using
        chart_source_mem_nhds (EuclideanSpace ℝ (Fin n)) p)
      ((hψ p hp).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  intro ε hε
  obtain ⟨u, hu, huLip, huerr, hud⟩ := Poincare.exists_contDiff_lipschitz_approx hRext hε
  refine ⟨u ∘ ψ, ?_, ?_, ?_⟩
  · intro x hx
    exact hu.comp_contMDiffAt (hψ x hx.1)
  · intro x hx
    have hh := huerr (ψ x)
    rw [← hReq hx.2] at hh
    simpa only [R, hleft x hx.1, Function.comp_apply, Real.dist_eq] using hh
  · intro x hx v
    let := normedAddCommGroupTangentSpaceVectorSpace (e x)
    let := normedSpaceTangentSpaceVectorSpace (e x)
    let := normedAddCommGroupTangentSpaceVectorSpace (ψ x)
    let := normedSpaceTangentSpaceVectorSpace (ψ x)
    have hdx : MDifferentiableAt (𝓡 n) (𝓡 n) e x :=
      (contMDiffAt_extChartAt' (n := ∞)
        (by simpa only [e, extChartAt_source] using hx.1)).mdifferentiableAt (by simp)
    have hdψ : mfderiv (𝓡 n) (𝓘(ℝ, TangentSpace (𝓡 n) p)) ψ x =
        A.symm.toContinuousLinearMap ∘L mfderiv (𝓡 n) (𝓡 n) e x := by
      rw [show ψ = A.symm ∘ e from rfl,
        mfderiv_comp x A.symm.differentiableAt.mdifferentiableAt hdx,
        mfderiv_eq_fderiv, A.symm.fderiv]
    have hψbound := (hball hx.2).2.1
    rw [hleft x hx.1] at hψbound
    rw [mvfderiv_comp x (hu.differentiable (by simp) (ψ x)).mdifferentiableAt
      ((hψ x hx.1).mdifferentiableAt (by simp))]
    simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
    change |fderiv ℝ u (ψ x) (mfderiv (𝓡 n) (𝓘(ℝ, TangentSpace (𝓡 n) p)) ψ x v)| ≤ _
    rw [hdψ, ← Real.norm_eq_abs]
    have hv := (A.symm.toContinuousLinearMap ∘L mfderiv (𝓡 n) (𝓡 n) e x).le_opNorm v
    have hn : ‖v‖ = g.tangentNorm x v := rfl
    rw [hn] at hv
    have hvbound := hv.trans (mul_le_mul_of_nonneg_right hψbound.le (Real.sqrt_nonneg _))
    have huapp := (fderiv ℝ u (ψ x)).le_opNorm
      ((A.symm.toContinuousLinearMap ∘L mfderiv (𝓡 n) (𝓡 n) e x) v)
    apply huapp.trans
    have hmult := mul_le_mul (hud (ψ x)) hvbound (norm_nonneg _)
      (L*c).property
    simpa only [NNReal.coe_mul, mul_assoc] using hmult

theorem sharp_local_distance_approx {c : ℝ≥0} (hc : 1 < (c : ℝ))
    (g : RiemannianMetric n M) (O p : M) :
    ∃ U : Set M, U ∈ 𝓝 p ∧ ∀ ε : ℝ, 0 < ε → ∃ f : M → ℝ,
      (∀ x ∈ U, ContMDiffAt (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f x) ∧
      (∀ x ∈ U, |f x - (g.edist O x).toReal| ≤ ε) ∧
      (∀ x ∈ U, ∀ v,
        |mvfderiv (𝓡 n) f x v| ≤ ((c : ℝ) * c) * g.tangentNorm x v) := by
  simpa only [NNReal.coe_one, one_mul] using
    sharp_local_lipschitz_approx hc g (F := fun x => (g.edist O x).toReal) (L := 1)
      (fun x y => by simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        g.abs_toReal_edist_sub_le O x y) p

end CheegerColding
