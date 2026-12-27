import PDEWeak.Charts
import KEBall.BedfordTaylorScaling
import PshLines.PlurisubharmonicPullback

/-!
# Dilation of a local Bedford–Taylor solution

For the chart e(z) = p + a z, normalize the potential by a⁻².
The Hessian determinant of each smooth approximation then pulls back
without a factor. The pushforward of the associated measure acquires
only the volume factor a^(-2n). Test functions compactly supported in
the physical domain allow passage to the decreasing limit.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Metric Set TopologicalSpace Filter InteriorCMA KEBall.BedfordTaylor
open scoped Topology ContDiff ENNReal
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
noncomputable section
namespace PDEWeak
variable {n : ℕ} {Ω V : Opens (ComplexModel n)} {p : ComplexModel n}
  {u f : ComplexModel n → ℝ} {a : ℝ}
local notation "X" => ComplexModel n

namespace BTScale

/-- The affine map taking chart coordinates to the physical domain. -/
def chart (p : X) {a : ℝ} (ha : 0 < a) : X ≃ₜ X where
  toFun z := p + a • z
  invFun z := a⁻¹ • (z-p)
  left_inv z := by simp only [add_sub_cancel_left, inv_smul_smul₀ ha.ne']
  right_inv z := by simp only [smul_inv_smul₀ ha.ne', add_sub_cancel]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def domain (e : X ≃ₜ X) (V : Opens X) : Opens X :=
  ⟨e '' (V : Set X), e.isOpenMap _ V.isOpen⟩

/-- Jacobian of the inverse chart in real dimension 2n. -/
def factor (n : ℕ) (a : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((a ^ (2*n))⁻¹)

theorem map_volume (p : X) (ha : 0 < a) (V : Opens X) :
    Measure.map (chart p ha) (volume.restrict (V : Set X)) =
      factor n a • volume.restrict (domain (chart p ha) V : Set X) := by
  let e := chart p ha
  have hm : Measure.map e volume = factor n a • (volume : Measure X) := by
    have hd : Module.finrank ℝ X = 2*n := by
      rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
      simp [ComplexModel]
    change Measure.map ((fun x : X => p + x) ∘ (fun x : X => a • x)) volume = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_addHaar_smul _ ha.ne',
      abs_of_nonneg (by positivity), Measure.map_smul, map_add_left_eq_self, hd]
    rfl
  have h := Measure.restrict_map (μ := volume) e.measurableEmbedding.measurable
    (domain e V).isOpen.measurableSet
  have he : e ⁻¹' (domain e V : Set X) = V := e.preimage_image _
  rw [he, hm, Measure.restrict_smul] at h
  exact h.symm

theorem map_determinantMeasure (p : X) (ha : 0 < a) (V : Opens X) (f : X → ℝ) :
    Measure.map (chart p ha) (determinantMeasure V (pull p a f)) =
      factor n a • determinantMeasure (domain (chart p ha) V) f := by
  let e := chart p ha
  have he := e.measurableEmbedding
  unfold determinantMeasure
  rw [← withDensity_smul_measure, ← map_volume]
  ext s hs
  rw [he.map_apply, withDensity_apply _ (he.measurable hs), withDensity_apply _ hs,
    Measure.restrict_map he.measurable hs, he.lintegral_map]
  rfl

theorem locallyBounded_zoom (hu : IsLocallyBoundedPshOn Ω u) (ha : 0 < a)
    (hm : MapsTo (chart p ha) V Ω) : IsLocallyBoundedPshOn V (zoom p a u) := by
  apply locallyBoundedPsh_const_mul (c := (a^2)⁻¹) (u := u ∘ chart p ha) _ (by positivity)
  constructor
  · exact (hu.1.comp_affine (a • ContinuousLinearMap.id ℂ X) p).mono hm
  · intro z hz
    obtain ⟨W, hzW, _, C, hC⟩ := hu.2 _ (hm hz)
    let U : Opens X := ⟨(V : Set X) ∩ chart p ha ⁻¹' (W : Set X),
      V.isOpen.inter (W.isOpen.preimage (chart p ha).continuous)⟩
    exact ⟨U, ⟨hz, hzW⟩, fun _ hy => hy.1, C, fun _ hy => hC _ hy.2⟩

theorem smooth_zoom (hu : IsSmoothPshOn Ω u) (ha : 0 < a)
    (hm : MapsTo (chart p ha) V Ω) : IsSmoothPshOn V (zoom p a u) := by
  apply isSmoothPshOn_of_coordinateHessian
  · exact contDiffOn_const.mul (hu.1.comp
      (show ContDiff ℝ ∞ (fun z : X => p + a • z) by fun_prop).contDiffOn hm)
  · intro z hz
    rw [hessian_zoom _ ha]
    exact hu.2.2 _ (hm hz)

theorem approximation_zoom {v : ℕ → X → ℝ} (hv : IsDecreasingApproximation Ω u v)
    (ha : 0 < a) (hm : MapsTo (chart p ha) V Ω) :
    IsDecreasingApproximation V (zoom p a u) (fun j => zoom p a (v j)) := by
  refine ⟨fun j => smooth_zoom (hv.1 j) ha hm, ?_, ?_⟩
  · exact fun z hz _ _ hij => mul_le_mul_of_nonneg_left (hv.2.1 _ (hm hz) hij) (by positivity)
  · exact fun z hz => (hv.2.2 _ (hm hz)).const_mul _

theorem map_smoothMeasure (p : X) (ha : 0 < a) (V : Opens X) (u : X → ℝ)
    (hv : IsSmoothPshOn V (zoom p a u)) (hu : IsSmoothPshOn (domain (chart p ha) V) u) :
    Measure.map (chart p ha) (smoothMeasure V (zoom p a u) hv) =
      factor n a • smoothMeasure (domain (chart p ha) V) u hu := by
  have he : (fun z => (complexHessian (zoom p a u) z).det.re) =
      pull p a (fun z => (complexHessian u z).det.re) := by
    funext z
    rw [hessian_zoom u ha]
    rfl
  change Measure.map (chart p ha)
    (determinantMeasure V (fun z => (complexHessian (zoom p a u) z).det.re)) = _
  rw [he, map_determinantMeasure]
  rfl

private theorem rel_image {W : Opens X} (e : X ≃ₜ X) (h : RelativelyCompactIn W V) :
    RelativelyCompactIn (domain e W) (domain e V) := by
  change IsCompact (closure (e '' (W : Set X))) ∧
    closure (e '' (W : Set X)) ⊆ e '' (V : Set X)
  rw [← e.image_closure]
  exact ⟨h.1.image e.continuous, image_mono h.2⟩

/-- Transport the weak equation by pushing forward the chart measure.
The argument uses compactly supported tests and works with locally finite
measures, including densities of infinite total mass. -/
theorem map_top (p : X) (ha : 0 < a) (V : Opens X)
    (hs : BTSolution (domain (chart p ha) V) u f)
    (hv : IsLocallyBoundedPshOn V (zoom p a u)) :
    Measure.map (chart p ha) (topMeasure hv) =
      factor n a • determinantMeasure (domain (chart p ha) V) f := by
  let e := chart p ha
  have he : e ⁻¹' (domain e V : Set X) = V := e.preimage_image _
  apply ambientMeasure_eq_of_smooth_test (U := domain e V)
  · rw [e.measurableEmbedding.map_apply, preimage_compl, he, topMeasure_compl hv]
  · rw [Measure.smul_apply, smul_eq_mul, hs.equation.2.1, mul_zero]
  · intro K hK hKV
    rw [e.measurableEmbedding.map_apply]
    exact topMeasure_finite_on_compact hv (e.isCompact_preimage.mpr hK)
      ((preimage_mono hKV).trans he.subset)
  · intro K hK hKV
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hs.equation.2.2.1 K hK hKV)
  intro φ
  have hφ : tsupport (φ ∘ e) ⊆ V := by
    rw [tsupport_comp_eq_preimage]
    exact (preimage_mono φ.tsupport_subset).trans he.subset
  obtain ⟨T, hT, hsupp, hTV, hc⟩ := exists_open_between_and_isCompact_closure
    (φ.hasCompactSupport.comp_homeomorph e) V.isOpen hφ
  let W : Opens X := ⟨T, hT⟩
  have hw : RelativelyCompactIn W V := ⟨hc, hTV⟩
  have hW : RelativelyCompactIn (domain e W) (domain e V) := rel_image e hw
  have hsupp' : tsupport φ ⊆ domain e W := by
    rw [tsupport_comp_eq_preimage] at hsupp
    intro y hy
    exact ⟨e.symm y, hsupp (by simpa using hy), e.apply_symm_apply _⟩
  obtain ⟨v, hv'⟩ := hs.equation.approximations_exist hW
  have hmap : MapsTo e W (domain e W) := mapsTo_image _ _
  have hz := approximation_zoom hv' ha hmap
  have h₁ := ((isLocalBedfordTaylorMeasure_top hv).2.2.2 W hw).2 _ hz (φ ∘ e)
    (φ.continuous.comp e.continuous) (φ.hasCompactSupport.comp_homeomorph e) hsupp
  have h₂ := ((hs.equation.2.2.2 _ hW).2 _ hv' φ φ.continuous φ.hasCompactSupport hsupp').const_smul
    (factor n a).toReal
  rw [e.measurableEmbedding.integral_map, integral_smul_measure]
  apply tendsto_nhds_unique h₁
  apply h₂.congr'
  filter_upwards with j
  have hmeas := map_smoothMeasure p ha W (v j) (hz.1 j) (hv'.1 j)
  rw [← integral_smul_measure, ← hmeas, e.measurableEmbedding.integral_map]
  rfl

end BTScale

open BTScale

/-- Pull the exact local equation back to any open chart. The normalized
potential has no extra determinant factor, even for a merely measurable
density with no global integrability bound. -/
theorem BTSolution.zoom (hs : BTSolution Ω u f) (ha : 0 < a)
    (hmap : MapsTo (fun z => p + a • z) V Ω) :
    BTSolution V (InteriorCMA.zoom p a u) (pull p a f) := by
  let e := BTScale.chart p ha
  have hsub : domain e V ≤ Ω := hmap.image_subset
  have hs' := hs.restrict hsub
  have hv := locallyBounded_zoom (p := p) (V := V) hs.equation.1 ha hmap
  have hvol := map_volume p ha V
  refine ⟨?_, ?_, ?_⟩
  · apply ae_of_ae_map (f := e) (p := fun y => 0 ≤ f y) e.measurableEmbedding.measurable.aemeasurable
    rw [hvol]
    exact Measure.ae_smul_measure hs'.nonnegative _
  · apply AEMeasurable.comp_measurable (f := e) (g := f) _ e.measurableEmbedding.measurable
    rw [hvol]
    exact hs'.measurable.smul_measure _
  · have hm : Measure.map e (topMeasure hv) =
        Measure.map e (determinantMeasure V (pull p a f)) :=
      (map_top p ha V hs' hv).trans (map_determinantMeasure p ha V f).symm
    have heq : topMeasure hv = determinantMeasure V (pull p a f) := by
      have h := congrArg (Measure.map e.toMeasurableEquiv.symm) hm
      exact e.toMeasurableEquiv.map_symm_map.symm.trans
        (h.trans e.toMeasurableEquiv.map_symm_map)
    rw [← heq]
    exact isLocalBedfordTaylorMeasure_top hv

end PDEWeak
