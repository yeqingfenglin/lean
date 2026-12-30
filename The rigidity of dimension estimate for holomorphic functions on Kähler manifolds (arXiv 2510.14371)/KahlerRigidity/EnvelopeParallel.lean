/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0. See licenses/PoincareLib-LICENSE.txt
and licenses/PoincareLib-NOTICE.txt.
Adapted from PoincareConjecture revision 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/Comparison/Synge/Isometry.lean.
-/
import KahlerRigidity.EnvelopeHessian
import KahlerRigidity.LiuParallel
import KahlerRigidity.LiuRicci
import PoincareLib.Geometry.Riemannian.Distance.SegmentSpeed
import PoincareLib.Geometry.Riemannian.Comparison.Laplacian.Branch.Complete
import PoincareLib.Geometry.Riemannian.Comparison.Volume.Conjugate.Realization.Junction

/-!
# Plane traces at a two-point maximum

The sum of the two index forms for a parallel field and its complex
rotation is nonpositive by nonnegative holomorphic bisectional curvature.
Consequently one may transport the lower bound for the plane trace
between the endpoints without any loss in the constant.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Filter PoincareMT
open scoped Topology ContDiff Manifold Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

open Envelope CoordinateExponential ConnectionVariation ConnectionAlongCurve ConjugateVariation

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {n : ℕ} {M : Type*} [MetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {γ : ℝ → M}
  {V : ℝ → EuclideanSpace ℝ (Fin n)}
  {D : LeviCivitaData g} (K : ParallelComplexStructure D)

private theorem planeTrace_parallel
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    {I : Set ℝ} (hI : IsOpen I) (hsub : Icc 0 1 ⊆ I) (hgeo : g.IsGeodesicOn γ I)
    (hV : ∀ t ∈ I, ContDiffAt ℝ ∞ (chartField γ (γ t) V) t ∧
      manifoldCovDerivAlong g γ V 1 t = 0)
    (hC : 0 < dist (γ 0) (γ 1))
    (hspeed : ∀ t ∈ Icc (0:ℝ) 1, g.tangentNorm (γ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = dist (γ 0) (γ 1))
    {φ f : M → ℝ} (hφ : SmoothGerm n φ (γ 0)) (hf : SmoothGerm n f (γ 1))
    (hpair : UpperPair φ f (γ 0) (γ 1)) :
    K.planeTrace f (γ 1) (V 1) ≤ K.planeTrace φ (γ 0) (V 0) := by
  let W := fun s => K.J (γ s) (V s)
  have hW (t : ℝ) (ht : t ∈ I) :
      ContDiffAt ℝ ∞ (chartField γ (γ t) W) t ∧ manifoldCovDerivAlong g γ W 1 t = 0 :=
    K.parallel_along_curve (Conjugate.Realization.contMDiffAt_of_isGeodesicOn hgeo ht)
      (hV t ht).1 (hV t ht).2
  obtain ⟨hi,hr⟩ := hessian_index D hd hI hsub hgeo (fun t ht => (hV t ht).1)
    hC hspeed hφ hf hpair
  obtain ⟨hi',hr'⟩ := hessian_index D hd hI hsub hgeo (fun t ht => (hW t ht).1)
    hC hspeed hφ hf hpair
  have hindex (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      intrinsicIndexIntegrand g D γ V t + intrinsicIndexIntegrand g D γ W t ≤ 0 := by
    have h := hb (γ t) (V t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
    rw [K.bisectional_eq_sum] at h
    unfold LeviCivitaData.curvatureTensor at h
    simp only [intrinsicIndexIntegrand,(hV t (hsub ht)).2,(hW t (hsub ht)).2,map_zero,
      zero_sub]
    dsimp [W]
    linarith only [h]
  have hsum : (∫ t in (0:ℝ)..1, intrinsicIndexIntegrand g D γ V t) +
      (∫ t in (0:ℝ)..1, intrinsicIndexIntegrand g D γ W t) ≤ 0 := by
    rw [← intervalIntegral.integral_add hi hi']
    have h := intervalIntegral.integral_mono_on zero_le_one (hi.add hi')
      (intervalIntegrable_const (c := (0:ℝ))) hindex
    simpa using h
  change D.hessian f (γ 1) (V 1) (V 1) + D.hessian f (γ 1) (W 1) (W 1) ≤
    D.hessian φ (γ 0) (V 0) (V 0) + D.hessian φ (γ 0) (W 0) (W 0)
  linarith only [hr,hr',hsum]

/-- Every complex line at the first endpoint has a parallel image of equal
length at the other endpoint. The two-point contact inequality compares
their plane traces, including at the cut locus. -/
theorem planeTrace_upper [ConnectedSpace M]
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    {x y : M} {φ f : M → ℝ} (hφ : SmoothGerm n φ x) (hf : SmoothGerm n f y)
    (hpair : UpperPair φ f x y) (v : TangentSpace (𝓡 n) x) :
    ∃ w : TangentSpace (𝓡 n) y, g.inner y w w = g.inner x v v ∧
      K.planeTrace f y w ≤ K.planeTrace φ x v := by
  by_cases heq : x = y
  · subst y
    have hm : IsLocalMax (fun z => f z - φ z) x := by
      have hc' : Tendsto (fun z => (z,z)) (𝓝 x) (𝓝 (x,x)) :=
        tendsto_id.prodMk_nhds tendsto_id
      filter_upwards [hc'.eventually hpair] with z hz
      simpa using hz
    have hh := (smooth_contact D hf hφ hm).2
    exact ⟨v,rfl,add_le_add (hh v) (hh (K.J x v))⟩
  obtain ⟨ε,hε,γ,hgeo,hx,hy,hseg⟩ :=
    g.exists_minimizing_geodesic_of_metricComplete hc x y
  subst x
  subst y
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-ε) (1 + ε) := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  have h0 := hsub (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
  have hd0 := (hgeo.contMDiffAt h0).mdifferentiableAt (by simp)
  have hvel0 := (hgeo.hasDerivAt_chart_at h0 (γ 0) (mem_extChartAt_source _)).1
  have hnorm := hgeo.initial_tangentNorm_eq_of_edist_segment hε rfl hvel0 hseg
  have hnorm0 : g.tangentNorm (γ 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) =
      dist (γ 0) (γ 1) := by
    have hr := congrArg ENNReal.toReal hnorm
    rw [ENNReal.toReal_ofReal (show 0 ≤ g.tangentNorm (γ 0) _ from Real.sqrt_nonneg _),
      deriv_chart_eq_velocity hd0 rfl,← hd] at hr
    exact hr
  obtain ⟨C,hC⟩ := hgeo.exists_constant_tangentNorm (by linarith)
  have hspeed (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      g.tangentNorm (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = dist (γ 0) (γ 1) :=
    (hC t (hsub ht)).trans ((hC 0 h0).symm.trans hnorm0)
  let a := -ε/2
  let b := 1 + ε/2
  have hab : a < b := by dsimp [a,b]; linarith
  have hsmall : Icc (0:ℝ) 1 ⊆ Ioo a b := by
    intro t ht
    constructor <;> dsimp [a,b] <;> linarith [ht.1,ht.2]
  have hlarge : Icc a b ⊆ Ioo (-ε) (1 + ε) := by
    intro t ht
    obtain ⟨ha,hb'⟩ := ht
    dsimp [a] at ha
    dsimp [b] at hb'
    constructor <;> linarith
  have hq : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ (Ioo (-ε) (1 + ε)) := fun t ht =>
    (Conjugate.Realization.contMDiffAt_of_isGeodesicOn hgeo ht).contMDiffWithinAt
  obtain ⟨P,_,hi,hP,hinner⟩ := exists_manifold_parallel_transport g hab isOpen_Ioo hq hlarge
  have ha : (0:ℝ) ∈ Icc a b := Ioo_subset_Icc_self (hsmall (by simp))
  have hb' : (1:ℝ) ∈ Icc a b := Ioo_subset_Icc_self (hsmall (by simp))
  let w := (P 0).inverse v
  have hw : P 0 w = v := (hi 0 ha).self_apply_inverse _
  refine ⟨P 1 w,?_,?_⟩
  · rw [hinner 1 hb',← hinner 0 ha,hw]
  · have hgeo' : g.IsGeodesicOn γ (Ioo a b) :=
      fun t ht => hgeo t (hlarge (Ioo_subset_Icc_self ht))
    have h := K.planeTrace_parallel (V := fun s => P s w) hd hb isOpen_Ioo hsmall hgeo'
      (fun t ht => hP t (Ioo_subset_Icc_self ht) w) (dist_pos.mpr heq) hspeed hφ hf hpair
    rw [hw] at h
    exact h

end KahlerRigidity.Liu.ParallelComplexStructure
