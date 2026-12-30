import KahlerRigidity.UniformWeightTrace
import PoincareLib.Geometry.Riemannian.Coordinates.Harmonic.Regularity.VectorGreen
import PoincareLib.Geometry.Riemannian.ScalarOperators.Divergence.Coordinates

/-!
# Green's formula for smooth fields and the retained metric volume

The proof follows the chart and partition argument of PoincareLib's
Measure.Green.Chart and Measure.Green.CompactSupport. Its Euclidean
identity is supplied by VectorGreen. The vector field here can be any
smooth section of the tangent bundle, without a gradient representation.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000
open Set Filter PoincareMT Metric MeasureTheory VectorField
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

open PoincareMT.LeviCivitaData
open private exists_local_chart_realization from
  PoincareLib.Geometry.Riemannian.ScalarOperators.Divergence.Coordinates
open private apply_eq_sum_coordinates from PoincareLib.Geometry.Riemannian.Measure.Green.Chart

variable {n : ℕ} {M : Type*} [MetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}

theorem density_divergence
    (D : LeviCivitaData g)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M)
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source)
    (he' : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {W : (x : M) → TangentSpace (𝓡 n) x} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ e.source)
    (hw : ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% W) (e x)) :
    g.pullbackVolumeDensity e x * divergence D W (e x) =
      ∑ i, fderiv ℝ (fun y => g.pullbackVolumeDensity e y *
        WithLp.ofLp (mpullback (𝓡 n) (𝓡 n) e W y) i) x
        (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  have heDiff : e.MDifferentiable (𝓡 n) (𝓡 n) := ⟨
    fun y hy => (he y hy).mdifferentiableWithinAt (by simp),
    fun y hy => (he' y hy).mdifferentiableWithinAt (by simp)⟩
  obtain ⟨g', D', V, hVo, hxV, _, hcoeff⟩ :=
    exists_local_chart_realization (g := g) e he heDiff hx
  have hef := (he x hx).contMDiffAt (e.open_source.mem_nhds hx)
  have hi (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ e.source) :
      (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible := ⟨heDiff.mfderiv hy, rfl⟩
  have hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact hi y hy
  have hmetric : ∀ᶠ y in 𝓝 x, ∀ a b : TangentSpace (𝓡 n) y,
      g'.inner y a b = g.inner (e y)
        (mfderiv (𝓡 n) (𝓡 n) e y a) (mfderiv (𝓡 n) (𝓡 n) e y b) := by
    filter_upwards [hVo.mem_nhds hxV] with y hy
    have hc := hcoeff y hy
    intro a b
    rw [show g'.inner y a b = g'.euclideanCoefficients y a b by rfl, hc]
    rfl
  let Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := mpullback (𝓡 n) (𝓡 n) e W
  have hY : ContDiffAt ℝ ∞ Y x := by
    have h := hw.mpullback_vectorField_preimage hef (hi x hx) (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)
    exact contMDiffAt_iff_contDiffAt.mp (by simpa using (Bundle.contMDiffAt_totalSpace.mp h).2)
  have ht : divergence D' Y x = divergence D W (e x) := by
    let _ : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) := by unfold TangentSpace; infer_instance
    let _ : FiniteDimensional ℝ (TangentSpace (𝓡 n) (e x)) := by unfold TangentSpace; infer_instance
    have htr : (D'.connection Y x).toLinearMap =
        (mfderiv (𝓡 n) (𝓡 n) e x).inverse.toLinearMap.comp
          ((D.connection W (e x)).toLinearMap.comp
            (mfderiv (𝓡 n) (𝓡 n) e x).toLinearMap) := by
      ext v
      exact D'.connection_mpullback_of_metric_pullback D hef hinv hmetric
        (hw.mdifferentiableAt (by simp)) v
    unfold divergence
    rw [htr,LinearMap.trace_comp_comm']
    congr 1
    ext v
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      hinv.self_of_nhds.self_apply_inverse]
  have hden : g'.pullbackVolumeDensity id =ᶠ[𝓝 x] g.pullbackVolumeDensity e := by
    filter_upwards [hmetric] with y hy
    unfold RiemannianMetric.pullbackVolumeDensity
    simp only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply]
    congr 2
    ext i j
    exact hy _ _
  rw [← hden.self_of_nhds,← ht]
  apply (D'.density_mul_trace_connection_eq_divergence (hY.differentiableAt (by simp))).trans
  refine Finset.sum_congr rfl fun i _ => ?_
  have hflux : (fun y => g'.pullbackVolumeDensity id y * WithLp.ofLp (Y y) i) =ᶠ[𝓝 x]
      (fun y => g.pullbackVolumeDensity e y * WithLp.ofLp (Y y) i) := by
    filter_upwards [hden] with y hy
    rw [hy]
  exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
    L (EuclideanSpace.basisFun (Fin n) ℝ i)) hflux.fderiv_eq

/-- The coordinate Green identity when the test function is supported inside
the chart. The integration uses the actual pulled-back metric density. -/
theorem integral_mul_divergence_chart_density
    (D : LeviCivitaData g)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M)
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {u : M → ℝ} {W : (x : M) → TangentSpace (𝓡 n) x}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hw : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% W))
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ e.target) :
    (∫ x in e.source, u (e x) * divergence D W (e x) * g.pullbackVolumeDensity e x) =
      -(∫ x in e.source, g.inner (e x) (D.gradient u (e x)) (W (e x)) *
        g.pullbackVolumeDensity e x) := by
  let U := chartPullback e u
  let V : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i x =>
    g.pullbackVolumeDensity e x * WithLp.ofLp (mpullback (𝓡 n) (𝓡 n) e W x) i
  have hU : ContDiff ℝ ∞ U := contDiff_chartPullback e he hu hc hs
  have hUc : HasCompactSupport U := hasCompactSupport_chartPullback e hc hs
  have hUs : tsupport U ⊆ e.source := tsupport_chartPullback_subset_source e hc hs
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hinv (x) (hx : x ∈ e.source) : (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible :=
    ⟨hD.mfderiv hx, rfl⟩
  have hV (i) (x) (hx : x ∈ tsupport U) : ContDiffAt ℝ 1 (V i) x := by
    have hx' := hUs hx
    have hef := he.contMDiffAt (e.open_source.mem_nhds hx')
    have hρ := (g.contDiffAt_pullbackVolumeDensity hef (hD.mfderiv_injective hx')).1
    have hgrad := (hw (e x)).mpullback_vectorField_preimage
      hef (hinv x hx') (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
    have hvec : ContDiffAt ℝ ∞ (mpullback (𝓡 n) (𝓡 n) e W) x := by
      exact contMDiffAt_iff_contDiffAt.mp (by simpa using (Bundle.contMDiffAt_totalSpace.mp hgrad).2)
    exact (hρ.mul ((EuclideanSpace.proj i).contDiff.contDiffAt.comp x hvec)).of_le
      (by norm_cast : (1 : ℕ∞ω) ≤ ∞)
  have hparts := Poincare.integral_mul_coordinate_divergence (hU.of_le (by simp)) hUc hV
  have hleft (x) (hx : x ∈ e.source) :
      U x * ∑ i, fderiv ℝ (V i) x (EuclideanSpace.basisFun (Fin n) ℝ i) =
        u (e x) * divergence D W (e x) * g.pullbackVolumeDensity e x := by
    rw [show U x = u (e x) from chartPullback_apply e u hx,
      ← density_divergence D e he hei hx (hw (e x))]
    ring
  have hright (x) (hx : x ∈ e.source) :
      (∑ i, fderiv ℝ U x (EuclideanSpace.basisFun (Fin n) ℝ i) * V i x) =
        g.inner (e x) (D.gradient u (e x)) (W (e x)) *
          g.pullbackVolumeDensity e x := by
    have hd (w : TangentSpace (𝓡 n) x) : fderiv ℝ U x w =
        mvfderiv (𝓡 n) u (e x) (mfderiv (𝓡 n) (𝓡 n) e x w) := by
      rw [(chartPullback_eventuallyEq e u hx).fderiv_eq]
      have hh := mvfderiv_comp x ((hu (e x)).mdifferentiableAt (by simp))
        (hD.mdifferentiableAt hx)
      have hh' := congrArg (fun L => L w) hh
      simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply] at hh'
      exact hh'
    calc
      _ = fderiv ℝ U x (mpullback (𝓡 n) (𝓡 n) e W x) *
          g.pullbackVolumeDensity e x := by
        rw [apply_eq_sum_coordinates, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [V]
        ring
      _ = _ := by
        rw [hd, mpullback,
          (hinv x hx).self_apply_inverse, D.inner_gradient]
  have hlzero (x) (hx : x ∉ e.source) :
      U x * ∑ i, fderiv ℝ (V i) x (EuclideanSpace.basisFun (Fin n) ℝ i) = 0 := by
    simp [U, chartPullback, indicator_of_notMem hx]
  have hrzero (x) (hx : x ∉ e.source) :
      (∑ i, fderiv ℝ U x (EuclideanSpace.basisFun (Fin n) ℝ i) * V i x) = 0 := by
    have hxU : x ∉ tsupport U := fun h => hx (hUs h)
    have hd : fderiv ℝ U x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hxU (tsupport_fderiv_subset ℝ h))
    simp [hd]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hlzero,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hrzero] at hparts
  convert hparts using 1
  · exact setIntegral_congr_fun e.open_source.measurableSet (fun x hx => (hleft x hx).symm)
  · congr 1
    exact setIntegral_congr_fun e.open_source.measurableSet (fun x hx => (hright x hx).symm)

variable [MeasurableSpace M] [BorelSpace M]

/-- Green's identity for the retained volume when the compact support lies
inside one smooth chart. -/
theorem integral_mul_divergence_of_tsupport_subset_chart
    (D : LeviCivitaData g)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M)
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {u : M → ℝ} {W : (x : M) → TangentSpace (𝓡 n) x}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hw : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% W))
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ e.target) :
    (∫ x, u x * divergence D W x ∂g.volumeMeasure) =
      -(∫ x, g.inner x (D.gradient u x) (W x) ∂g.volumeMeasure) := by
  have hl : (∫ x in e.target, u x * divergence D W x ∂g.volumeMeasure) =
      ∫ x, u x * divergence D W x ∂g.volumeMeasure :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), zero_mul]
  have hr : (∫ x in e.target, g.inner x (D.gradient u x) (W x) ∂g.volumeMeasure) =
      ∫ x, g.inner x (D.gradient u x) (W x) ∂g.volumeMeasure :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [D.gradient_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), map_zero]
      rfl
  rw [← hl, ← hr,
    g.integral_target_eq_integral_pullback_density e he hei
      (f := fun x => u x * divergence D W x)
      (hu.continuous.mul (divergence_smooth D hw).continuous).continuousOn,
    g.integral_target_eq_integral_pullback_density e he hei
      (show Continuous (fun x => g.inner x (D.gradient u x) (W x)) from
        (show ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ _ from fun x =>
          (inner_reg g (Eventually.of_forall (D.contMDiff_gradient hu))
            (Eventually.of_forall hw) (x := x)).self_of_nhds).continuous).continuousOn]
  exact integral_mul_divergence_chart_density D e he hei hu hw hc hs


end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
