import PoincareLib.Geometry.Riemannian.Measure.HausdorffDensity.LocalDistance
import PoincareLib.Geometry.Riemannian.Distance.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Local coordinate control by the intrinsic metric -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Manifold PoincareMT
open scoped Topology ContDiff Manifold Bundle NNReal ENNReal

namespace KahlerRigidity.Liu

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X}

/-- The real chart is locally Lipschitz for the Riemannian distance, by
the operator norm bound on its differential and the length inequality. -/
theorem chart_control (hd : ∀ x y, dist x y = (g.edist x y).toReal) (p : X) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ y in 𝓝 p,
      dist (extChartAt (𝓡 n) p y) (extChartAt (𝓡 n) p p) ≤ L * dist p y := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : X → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let c := extChartAt (𝓡 n) p
  obtain ⟨L,hL,hl⟩ := eventually_enorm_mfderiv_extChartAt_lt (𝓡 n) p
  have hmem := inter_mem (extChartAt_source_mem_nhds (I := 𝓡 n) p) hl
  obtain ⟨V,hV,_,h⟩ := Poincare.exists_nhds_edist_le_mul_riemannianEDist_of_mfderiv_le
    (f := c) (I := 𝓡 n) hmem
    (fun y hy => contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hy.1))
    hL (fun y hy => hy.2.le)
  refine ⟨L, L.coe_nonneg, ?_⟩
  filter_upwards [hV] with y hy
  have he : EDist.edist (c p) (c y) ≤ (L : ℝ≥0∞) * g.edist p y :=
    h p (mem_of_mem_nhds hV) y hy
  have hfinite : g.edist p y ≠ ⊤ ∨ g.edist p y = ⊤ := ne_or_eq _ _
  rcases hfinite with hfin|hinf
  · have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) he
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ← hd, dist_comm (c p)] at ht
    exact ht
  · have hz : dist p y = 0 := by rw [hd, hinf, ENNReal.toReal_top]
    rw [dist_eq_zero.mp hz, dist_self, dist_self, mul_zero]

/-- A smooth coordinate function with values in any real normed space
has the upper bound required by the Taylor jet construction. -/
theorem smooth_control {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (p : X) {f : X → E}
    (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ f p) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ y in 𝓝 p, dist (f y) (f p) ≤ L * dist p y := by
  let c := extChartAt (𝓡 n) p
  have hp : p ∈ c.source := mem_extChartAt_source _
  have hs : ContDiffAt ℝ 1 (f ∘ c.symm) (c p) := by
    apply contMDiffAt_iff_contDiffAt.mp
    have hf' : ContMDiffAt (𝓡 n) 𝓘(ℝ, E) 1 f (c.symm (c p)) := by
      rw [c.left_inv hp]
      exact hf.of_le (by simp)
    exact hf'.comp (c p) ((contMDiffWithinAt_extChartAt_symm_target
      (n := 1) p (c.map_source hp)).contMDiffAt (extChartAt_target_mem_nhds' (c.map_source hp)))
  obtain ⟨B,T,hT,hB⟩ := hs.exists_lipschitzOnWith
  obtain ⟨L,hL,hl⟩ := chart_control hd p
  refine ⟨B*L, mul_nonneg B.coe_nonneg hL, ?_⟩
  filter_upwards [hl, extChartAt_source_mem_nhds (I := 𝓡 n) p,
    (continuousAt_extChartAt (I := 𝓡 n) p).preimage_mem_nhds hT] with y hy hyc hyt
  have h := hB.dist_le_mul (c y) hyt (c p) (mem_of_mem_nhds hT)
  rw [Function.comp_apply, Function.comp_apply, c.left_inv hyc, c.left_inv hp] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hy B.coe_nonneg)

end KahlerRigidity.Liu
