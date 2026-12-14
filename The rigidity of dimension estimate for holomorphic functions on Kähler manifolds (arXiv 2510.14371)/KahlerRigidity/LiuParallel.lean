/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0 as described in the file LICENSE.
The local realization and coordinate arguments adapt PoincareConjecture
62db01af9388dc1d9b56b66d6674f4c09b2318a2, PoincareLib/Geometry/Riemannian/
Splitting/ParallelGradient/CoordinateField and Connection/Variation/Manifold.
-/
import KahlerRigidity.LiuPluriharmonic
import PoincareLib.Geometry.Riemannian.Connection.AlongCurve.Manifold
import PoincareLib.Geometry.Riemannian.Curvature.SectionalBounds

/-!
# From a parallel complex structure to a parallel field along a curve

The parallelism assumption is the usual identity on smooth local sections.
In a chart it gives the derivative of the matrix representing the complex
structure, by testing on constant coordinate fields. The product rule then
transports any parallel field along a smooth curve.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter VectorField PoincareMT
open PoincareMT.ConnectionAlongCurve PoincareMT.ConnectionVariation
open PoincareMT.CoordinateExponential
open scoped Topology ContDiff Manifold Bundle

namespace KahlerRigidity.Liu

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {n : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g}

/-- Evaluating a field pulled back by the inverse chart at the chart
coordinate gives the differential of the chart applied to that field. -/
private theorem chart_pullback_at {a x : X} (hx : x ∈ (extChartAt (𝓡 n) a).source)
    (V : (y : X) → TangentSpace (𝓡 n) y) :
    mpullback (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm V (extChartAt (𝓡 n) a x) =
      mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) x (V x) := by
  let c := extChartAt (𝓡 n) a
  have hi : (mfderiv (𝓡 n) (𝓡 n) c.symm (c x)).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm (c.map_source hx)
  have hid := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 n) hx
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hid
  have hv : mfderiv (𝓡 n) (𝓡 n) c.symm (c x)
      (mfderiv (𝓡 n) (𝓡 n) c x (V x)) = V x :=
    congrArg (fun L => L (V x)) hid
  apply hi.injective
  rw [mpullback, hi.self_apply_inverse, hv]
  exact congrArg (fun y => (show EuclideanSpace ℝ (Fin n) from V y)) (c.left_inv hx)

/-- Coordinate formula for the retained Levi-Civita connection at a point,
obtained by realizing the chart metric in a Euclidean neighborhood. -/
private theorem chart_connection (D : LeviCivitaData g)
    {a x : X} (hx : x ∈ (extChartAt (𝓡 n) a).source)
    {V : (y : X) → TangentSpace (𝓡 n) y}
    (hV : ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) x) :
    let c := extChartAt (𝓡 n) a
    let G := mpullback (𝓡 n) (𝓡 n) c.symm V
    ContDiffAt ℝ ∞ G (c x) ∧ ∀ u : TangentSpace (𝓡 n) x,
      fderiv ℝ G (c x) (mfderiv (𝓡 n) (𝓡 n) c x u) +
        coordinateChristoffel (g.pullbackCoefficients c.symm) (c x)
          (mfderiv (𝓡 n) (𝓡 n) c x u) (G (c x)) =
        mfderiv (𝓡 n) (𝓡 n) c x (D.connection V x u) := by
  intro c G
  let p := c x
  have hp : p ∈ c.target := c.map_source hx
  have hc : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c.symm p :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) a hp).contMDiffAt
      (extChartAt_target_mem_nhds' hp)
  have hi (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ c.target) :
      (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hy
  obtain ⟨gE, DE, U, hU, hpU, _, hE⟩ :=
    RiemannianMetric.exists_local_realization (isOpen_extChartAt_target a) hp
      (g.pullbackCoefficients c.symm) (g.contDiffOn_chartCoefficients a)
      (fun y _ b d => g.symm _ _ _)
      (fun y hy b hb => by
        apply g.pos (c.symm y)
        intro hzero
        apply hb
        apply (hi y hy).injective
        rw [map_zero]
        exact hzero)
  have heq : gE.euclideanCoefficients =ᶠ[𝓝 p] g.pullbackCoefficients c.symm := by
    filter_upwards [hU.mem_nhds hpU] with y hy
    exact hE y hy
  have hinv : ∀ᶠ y in 𝓝 p, (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible :=
    Filter.mem_of_superset (extChartAt_target_mem_nhds' hp) hi
  have hmetric : ∀ᶠ y in 𝓝 p, ∀ b d : EuclideanSpace ℝ (Fin n),
      gE.inner y b d = g.inner (c.symm y)
        (mfderiv (𝓡 n) (𝓡 n) c.symm y b)
        (mfderiv (𝓡 n) (𝓡 n) c.symm y d) := by
    filter_upwards [heq] with y hy b d
    exact congrArg (fun B => B b d) hy
  have hleft : c.symm p = x := c.left_inv hx
  have hV' : ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) (c.symm p) :=
    hleft.symm ▸ hV
  have hG : ContDiffAt ℝ ∞ G p := by
    have h := hV'.mpullback_vectorField_preimage hc (hi p hp) (by simp)
    rw [Bundle.contMDiffAt_totalSpace] at h
    apply contMDiffAt_iff_contDiffAt.mp
    simpa using h.2
  refine ⟨hG, fun u => ?_⟩
  let w := mfderiv (𝓡 n) (𝓡 n) c x u
  have hid := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 n) hx
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hid
  have hwu : mfderiv (𝓡 n) (𝓡 n) c.symm p w = u := congrArg (fun L => L u) hid
  have hc' := DE.connection_mpullback_of_metric_pullback D hc hinv hmetric
    (hV'.mdifferentiableAt (by simp)) w
  have hd : DifferentiableAt ℝ G p := hG.differentiableAt (by simp)
  rw [DE.connection_eq_fderiv_add hd] at hc'
  unfold LeviCivitaData.euclideanConnection at hc'
  rw [DE.connection_const_eq_inverse] at hc'
  have hΓ : coordinateChristoffel gE.euclideanCoefficients p w (G p) =
      coordinateChristoffel (g.pullbackCoefficients c.symm) p w (G p) := by
    simp only [coordinateChristoffel, heq.self_of_nhds, heq.fderiv_eq]
  rw [← hΓ]
  refine hc'.trans ?_
  apply (hi p hp).injective
  rw [(hi p hp).self_apply_inverse, hwu]
  have hh : mfderiv (𝓡 n) (𝓡 n) c.symm p
      (mfderiv (𝓡 n) (𝓡 n) c x (D.connection V x u)) = D.connection V x u :=
    congrArg (fun L => L (D.connection V x u)) hid
  rw [hh]
  exact congrArg (fun y => (show EuclideanSpace ℝ (Fin n) from D.connection V y u)) hleft

/-- The covariant derivative along a curve of a smooth local field
agrees with the connection acting in the velocity direction. -/
theorem connection_along_curve (D : LeviCivitaData g)
    {q : ℝ → X} {t : ℝ} (hq : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t)
    {V : (y : X) → TangentSpace (𝓡 n) y}
    (hV : ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) (q t)) :
    ContDiffAt ℝ ∞ (chartField q (q t) (fun s => V (q s))) t ∧
      manifoldCovDerivAlong g q (fun s => V (q s)) 1 t =
        D.connection V (q t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) := by
  let c := extChartAt (𝓡 n) (q t)
  let G := mpullback (𝓡 n) (𝓡 n) c.symm V
  let W := chartField q (q t) (fun s => V (q s))
  have hx : q t ∈ c.source := mem_extChartAt_source _
  obtain ⟨hs, hc⟩ := chart_connection D hx hV
  have heq : W =ᶠ[𝓝 t] G ∘ c ∘ q := by
    filter_upwards [hq.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (q t)).mem_nhds hx)] with s h
    exact (chart_pullback_at h V).symm
  have hq' := contDiffAt_chart_curve hq hx
  have hs' : ContDiffAt ℝ ∞ W t := (hs.comp t hq').congr_of_eventuallyEq heq
  have hd := mfderiv_comp t
    ((show ContMDiffAt (𝓡 n) (𝓡 n) ∞ c (q t) from contMDiffAt_extChartAt).mdifferentiableAt
      (by simp)) (hq.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  have hvel : fderiv ℝ (c ∘ q) t 1 =
      mfderiv (𝓡 n) (𝓡 n) c (q t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) :=
    congrArg (fun L => L 1) hd
  refine ⟨hs', ?_⟩
  apply (isInvertible_mfderiv_extChartAt hx).injective
  rw [manifoldCovDerivAlong_in_chart g (q t) hx hq.continuousAt
    (hq'.differentiableAt (by simp)) (hs'.differentiableAt (by simp))]
  change fderiv ℝ W t 1 + coordinateChristoffel (g.pullbackCoefficients c.symm)
    (c (q t)) (fderiv ℝ (c ∘ q) t 1) (W t) = _
  rw [heq.fderiv_eq, fderiv_comp t (hs.differentiableAt (by simp))
    (hq'.differentiableAt (by simp)), ContinuousLinearMap.comp_apply, hvel, heq.self_of_nhds]
  exact hc _

namespace ParallelComplexStructure

variable (K : ParallelComplexStructure D)

/-- The complex structure sends parallel fields along a smooth curve to
parallel fields. The field need only be given along the curve. -/
theorem parallel_along_curve {q : ℝ → X} {t : ℝ}
    (hq : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t)
    {V : (s : ℝ) → TangentSpace (𝓡 n) (q s)}
    (hV : ContDiffAt ℝ ∞ (chartField q (q t) V) t)
    (hdV : manifoldCovDerivAlong g q V 1 t = 0) :
    ContDiffAt ℝ ∞ (chartField q (q t) (fun s => K.J (q s) (V s))) t ∧
      manifoldCovDerivAlong g q (fun s => K.J (q s) (V s)) 1 t = 0 := by
  let c := extChartAt (𝓡 n) (q t)
  have hx : q t ∈ c.source := mem_extChartAt_source _
  let L : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun s => mfderiv (𝓡 n) (𝓡 n) c (q s)
  let A : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun s => (L s).comp ((K.J (q s)).comp (L s).inverse)
  let Γ := parallelCoefficient (g.pullbackCoefficients c.symm) (c ∘ q) t
  have hL : ∀ᶠ s in 𝓝 t, (L s).IsInvertible := by
    filter_upwards [hq.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (q t)).mem_nhds hx)] with s hs
    exact isInvertible_mfderiv_extChartAt hs
  have hA (w : EuclideanSpace ℝ (Fin n)) :
      ContDiffAt ℝ ∞ (fun s => A s w) t ∧
        HasDerivAt (fun s => A s w) (Γ (A t w) - A t (Γ w)) t := by
    let Z := mpullback (𝓡 n) (𝓡 n) c (fun _ => w)
    have hZ : ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Z) (q t) := by
      have hw : ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
          (fun y : EuclideanSpace ℝ (Fin n) => Bundle.TotalSpace.mk'
            (EuclideanSpace ℝ (Fin n)) y (E := TangentSpace (𝓡 n)) w) (c (q t)) := by
        rw [Bundle.contMDiffAt_totalSpace]
        exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := w)⟩
      have hchart : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c (q t) := contMDiffAt_extChartAt
      exact hw.mpullback_vectorField_preimage hchart (isInvertible_mfderiv_extChartAt hx) (by simp)
    have hZeq : chartField q (q t) (fun s => Z (q s)) =ᶠ[𝓝 t] fun _ => w := by
      filter_upwards [hL] with s hs
      exact hs.self_apply_inverse _
    obtain ⟨hZs, hZd⟩ := connection_along_curve D hq hZ
    obtain ⟨hJs, hJd⟩ := connection_along_curve D hq (K.smooth Z (q t) hZ)
    have hz := (hasDerivAt_chartField g hq hx (hZs.differentiableAt (by simp))).unique
      ((hasDerivAt_const t w).congr_of_eventuallyEq hZeq)
    change L t (manifoldCovDerivAlong g q (fun s => Z (q s)) 1 t) +
      Γ (chartField q (q t) (fun s => Z (q s)) t) = 0 at hz
    rw [hZd, hZeq.self_of_nhds] at hz
    let u := mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1
    have hJ := hasDerivAt_chartField g hq hx (hJs.differentiableAt (by simp))
    change HasDerivAt (fun s => A s w)
      (L t (manifoldCovDerivAlong g q (fun s => K.J (q s) (Z (q s))) 1 t) + Γ (A t w)) t at hJ
    have hw : L t (K.J (q t) (D.connection Z (q t) u)) = -(A t (Γ w)) := by
      have hh := congrArg (A t) (eq_neg_of_add_eq_zero_left hz)
      rw [map_neg] at hh
      change L t (K.J (q t) ((L t).inverse (L t (D.connection Z (q t) u)))) =
        -(A t (Γ w)) at hh
      rw [hL.self_of_nhds.inverse_apply_self] at hh
      exact hh
    rw [hJd, K.parallel _ _ hZ, hw, add_comm, ← sub_eq_add_neg] at hJ
    exact ⟨hJs, hJ⟩
  let U := chartField q (q t) V
  let Y := fun s => K.J (q s) (V s)
  have hYA : chartField q (q t) Y =ᶠ[𝓝 t] fun s => A s (U s) := by
    filter_upwards [hL] with s hs
    change L s (K.J (q s) (V s)) = L s (K.J (q s) ((L s).inverse (L s (V s))))
    rw [hs.inverse_apply_self]
  have hU : HasDerivAt U (Γ (U t)) t := by
    have hd := hasDerivAt_chartField g hq hx (hV.differentiableAt (by simp))
    change HasDerivAt U (L t (manifoldCovDerivAlong g q V 1 t) + Γ (U t)) t at hd
    rwa [hdV, map_zero, zero_add] at hd
  have hAs : ContDiffAt ℝ ∞ A t := contDiffAt_operator_of_apply fun w => (hA w).1
  have hYs : ContDiffAt ℝ ∞ (chartField q (q t) Y) t :=
    (hAs.clm_apply hV).congr_of_eventuallyEq hYA
  have hAd := (hAs.differentiableAt (by simp)).hasDerivAt
  have hmul := (hAd.clm_apply (hasDerivAt_const t (U t))).unique (hA (U t)).2
  simp only [map_zero, add_zero] at hmul
  have hYd := hAd.clm_apply hU
  rw [hmul, sub_add_cancel] at hYd
  refine ⟨hYs, ?_⟩
  apply hL.self_of_nhds.injective
  have htest := (hasDerivAt_chartField g hq hx (hYs.differentiableAt (by simp))).unique
    (hYd.congr_of_eventuallyEq hYA)
  change L t (manifoldCovDerivAlong g q Y 1 t) + Γ (chartField q (q t) Y t) =
    Γ (A t (U t)) at htest
  rw [hYA.self_of_nhds] at htest
  rw [map_zero]
  exact add_right_cancel (htest.trans (zero_add _).symm)

/-- The normalized holomorphic sectional curvature, with the slot
conventions of the retained Levi-Civita curvature tensor. -/
theorem sectional_J (x : X) (u : TangentSpace (𝓡 n) x) :
    D.sectionalCurvature x u (K.J x u) =
      g.inner x (D.curvature x (K.J x u) u u) (K.J x u) / (g.inner x u u) ^ 2 := by
  have horth : g.inner x u (K.J x u) = 0 := by
    have h := K.skew x u u
    rw [g.symm x (K.J x u) u] at h
    linarith
  unfold LeviCivitaData.sectionalCurvature
  rw [K.isometry, horth, zero_pow (by decide : 2 ≠ 0), sub_zero, ← pow_two,
    D.curvatureTensor_swap_first x u (K.J x u),
    D.curvatureTensor_swap_last x (K.J x u) u, neg_neg]
  rfl

end ParallelComplexStructure
end KahlerRigidity.Liu
