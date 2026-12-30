/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0 as described in the file LICENSE.
The coordinate change below adapts the local isometry calculation of
PoincareLib/Geometry/Riemannian/SpaceForm/LocalIsometry/Geodesic.lean,
commit 62db01af9388dc1d9b56b66d6674f4c09b2318a2.
-/
import KahlerRigidity.FlatHolomorphic
import PoincareLib.Geometry.Riemannian.Comparison.Injectivity.Radius.TwoGeodesics

/-!
# Recentring an exponential parametrization with constant pullback metric

Straight lines are geodesics for the constant pullback metric. Geodesic
uniqueness then identifies translation in the source with the complete
exponential at the translated base point. In particular, two preimages
give an affine change of sheet on the whole source.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter PoincareMT PoincareMT.RiemannianMetric
open scoped Manifold ContDiff Topology Bundle ENNReal

namespace KahlerRigidity.FlatCovering

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "IR" => 𝓡 m

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

/-- Express a smooth local parametrization in a chart of its target. -/
private theorem chart_pullback {e : E → X} (he : ContMDiff IR IR ∞ e)
    (p : X) {x : E} (hx : e x ∈ (extChartAt IR p).source) (u v : E) :
    let F := (extChartAt IR p) ∘ e
    g.pullbackCoefficients e x u v = g.pullbackCoefficients (extChartAt IR p).symm
      (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) := by
  intro F
  let c := extChartAt IR p
  have hf : ContDiffAt ℝ ∞ F x := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hx)).comp x (he x))
  have hd := (contMDiffOn_extChartAt_symm (I := IR) (n := ∞) p).contMDiffAt
    ((isOpen_extChartAt_target (I := IR) p).mem_nhds (c.map_source hx))
  have heq : (c.symm ∘ F) =ᶠ[𝓝 x] e := by
    filter_upwards [(he x).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source p).mem_nhds hx)] with y hy
    exact c.left_inv hy
  have hderiv := mfderiv_comp x (hd.mdifferentiableAt (by simp))
    (hf.differentiableAt (by simp)).mdifferentiableAt
  rw [heq.mfderiv_eq, mfderiv_eq_fderiv] at hderiv
  unfold pullbackCoefficients
  rw [hderiv, ← heq.self_of_nhds]
  rfl

/-- The image of each affine line is a geodesic. -/
theorem geodesic_of_constant_metric {p : X} {e : E → X}
    (he : ContMDiff IR IR ∞ e) (hmet : ∀ x u v, g.pullbackCoefficients e x u v =
      g.inner p u v) (a v : E) :
    g.IsGeodesicOn (fun t : ℝ => e (a + t • v)) univ := by
  let q : ℝ → E := fun t => a + t • v
  have hq (t : ℝ) : HasDerivAt q v t := by
    simpa only [q, id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add a
  have hB : g.pullbackCoefficients e = fun _ : E => (g.inner p : E →L[ℝ] E →L[ℝ] ℝ) := by
    ext x u w
    exact hmet x u w
  have hΓ (x : E) : coordinateChristoffel (g.pullbackCoefficients e) x v v = 0 := by
    have hh : metricKoszulCovector (0 : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) v v = 0 := by
      ext w
      simp [metricKoszulCovector]
    rw [coordinateChristoffel, hB, fderiv_const_apply, hh, map_zero]
  intro t _
  let r := e (q t)
  let c := extChartAt IR r
  let F := c ∘ e
  refine ⟨r,F ∘ q,fun s => fderiv ℝ F (q s) v,?_⟩
  have hr : e (q t) ∈ c.source := mem_extChartAt_source _
  filter_upwards [((he (q t)).continuousAt.comp (hq t).continuousAt).preimage_mem_nhds
    ((isOpen_extChartAt_source r).mem_nhds hr)] with s hs
  have hs' : e (q s) ∈ c.source := hs
  refine ⟨(c.left_inv hs').symm,c.map_source hs',?_⟩
  have hF : ContDiffAt ℝ ∞ F (q s) := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_extChartAt' (by simpa only [c, extChartAt_source] using hs')).comp _ (he _))
  have hm : ∀ᶠ y in 𝓝 (q s), ∀ u w, g.pullbackCoefficients e y u w =
      g.pullbackCoefficients c.symm (F y) (fderiv ℝ F y u) (fderiv ℝ F y w) := by
    filter_upwards [(he (q s)).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source r).mem_nhds hs')] with y hy u w
    exact chart_pullback he r hy u w
  have hi : (g.pullbackCoefficients e (q s)).IsInvertible := by
    rw [hB]
    exact g.inner_isInvertible p
  have hsurj : Function.Surjective (fderiv ℝ F (q s)) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
    intro u w huw
    apply hi.injective
    ext z
    change fderiv ℝ F (q s) u = fderiv ℝ F (q s) w at huw
    rw [hm.self_of_nhds u z, hm.self_of_nhds w z, huw]
  have htarget := c.map_source hs'
  exact hasDerivAt_geodesic_change_coordinates (B := g.pullbackCoefficients e)
    (C := g.pullbackCoefficients c.symm) (f := F) (q := q) (w := fun _ => v) (t := s)
    ((g.contDiffAt_pullbackCoefficients (he (q s))).differentiableAt (by simp))
    (((g.contDiffOn_chartCoefficients r _ htarget).contDiffAt
      ((isOpen_extChartAt_target (I := IR) r).mem_nhds htarget)).differentiableAt (by simp))
    hi (g.isInvertible_chartCoefficients r htarget) (fun u w => g.symm _ _ _)
    hF hsurj hm (hq s) (by rw [hΓ,neg_zero]; exact hasDerivAt_const _ _)

/-- Translating the parametrization simply changes the pole and initial
velocity of the exponential. No injectivity radius is required. -/
theorem recenter (hc : MetricComplete g) {p : X} {e : E → X}
    (he : ContMDiff IR IR ∞ e) (hmet : ∀ x u v, g.pullbackCoefficients e x u v =
      g.inner p u v) (a v : E) :
    e (a+v) = g.globalExponential hc (e a) (mfderiv IR IR e a v) := by
  let q : ℝ → E := fun t => a + t • v
  let γ := e ∘ q
  have hγ := geodesic_of_constant_metric he hmet a v
  have h0 : γ 0 = e a := by simp [γ,q]
  have h1 : γ 1 = e (a+v) := by simp [γ,q]
  have hq : HasDerivAt q v 0 := by
    simpa only [q, id_eq, one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add a
  have hchart := (contMDiffAt_extChartAt' (I := IR) (n := ∞)
    (mem_chart_source _ (e a))).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp a hchart ((he a).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,mfderiv_extChartAt_self] at hchain
  have hd : HasFDerivAt ((extChartAt IR (e a)) ∘ e) (mfderiv IR IR e a) a := by
    have hh := (hchart.comp a ((he a).mdifferentiableAt (by simp))).differentiableAt.hasFDerivAt
    rw [hchain] at hh
    exact hh
  refine h1.symm.trans (g.globalExponential_eq_endpoint hc (e a) _
    (γ := γ) (fun t _ => hγ t (mem_univ _)) h0 ?_).symm
  exact hd.comp_hasDerivAt_of_eq 0 hq (by simp [q])

end KahlerRigidity.FlatCovering
