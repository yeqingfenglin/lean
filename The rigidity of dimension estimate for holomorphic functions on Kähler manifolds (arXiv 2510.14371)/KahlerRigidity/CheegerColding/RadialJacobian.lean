import PoincareLib.Geometry.Riemannian.Comparison.Volume.Polar.Assembly
import PoincareLib.Geometry.Riemannian.Comparison.Volume.Transverse.CutoffComparison

/-!
# Radial contraction in an exponential chart

For a precompact intrinsic ball with nonnegative Ricci curvature, remove
the terminal minimizing vectors of a normalized radial exponential. Its
remaining domain covers the ball up to volume zero, is invariant under
positive contractions, and has nonincreasing Cartesian volume density
along rays. All distances along the contraction are intrinsic.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Poincare.VolumeComparison Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Bundle

namespace KahlerRigidity.CheegerColding

variable {n : ℕ}

/-- At curvature zero the radial powers cancel. This gives a pointwise
comparison of the Cartesian densities, including at the zero vector. -/
private theorem radial_density_smul {R : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      AntitoneOn (fun r : ℝ =>
        (r ^ (n-1) * U.indicator ρ (r • (θ : EuclideanSpace ℝ (Fin n)))) /
          r ^ (n-1)) (Ioo 0 R))
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ U) (hR : ‖v‖ < R)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hav : a • v ∈ U) :
    ρ v ≤ ρ (a • v) := by
  classical
  by_cases hv0 : v = 0
  · simp [hv0]
  have hp := norm_pos_iff.mpr hv0
  let θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨‖v‖⁻¹ • v,by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hp.ne']⟩
  have he : ‖v‖ • (θ : EuclideanSpace ℝ (Fin n)) = v := smul_inv_smul₀ hp.ne' v
  have he' : (a * ‖v‖) • (θ : EuclideanSpace ℝ (Fin n)) = a • v := by
    rw [← smul_smul,he]
  have ht := mul_pos ha hp
  have hle := mul_le_of_le_one_left hp.le ha'
  have hc := h θ (show a*‖v‖ ∈ Ioo 0 R from ⟨ht,hle.trans_lt hR⟩)
    (show ‖v‖ ∈ Ioo 0 R from ⟨hp,hR⟩) hle
  simpa only [he,he',indicator_of_mem hv,indicator_of_mem hav,
    mul_div_cancel_left₀ _ (pow_ne_zero (n-1) hp.ne'),
    mul_div_cancel_left₀ _ (pow_ne_zero (n-1) ht.ne')] using hc

/-- Equality in the triangle inequality gives the length of the last leg. -/
private theorem remaining_distance {M : Type*} [PseudoEMetricSpace M]
    {p x y : M} {a r : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hr : 0 ≤ r)
    (hx : edist p x = ENNReal.ofReal r) (hy : edist p y = ENNReal.ofReal (a*r))
    (hxy : edist x y ≤ ENNReal.ofReal ((1-a)*r)) :
    edist x y = ENNReal.ofReal ((1-a)*r) := by
  refine le_antisymm hxy ?_
  have h := edist_triangle p y x
  rw [hx,hy,edist_comm y x] at h
  apply ENNReal.le_of_add_le_add_left (ENNReal.ofReal_ne_top (r := a*r))
  rw [← ENNReal.ofReal_add (mul_nonneg ha hr) (mul_nonneg (sub_nonneg.mpr ha') hr),
    show a*r + (1-a)*r = r by ring]
  exact h

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T3Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- A full-volume, injective, radially stable parametrization of a ball.
Only nonnegative Ricci curvature on this ball is needed. The exponent
of the eventual measure contraction comes from the Euclidean dilation
of the domain. -/
theorem exists_radial_chart (g : RiemannianMetric n M) (p : M) (hn : 1 ≤ n)
    {R : ℝ} (hR : 0 < R) (hcompact : IsCompact (closure (g.ball p R)))
    (D : LeviCivitaData g)
    (hRic : ∀ x ∈ g.ball p R, ∀ v : TangentSpace (𝓡 n) x, 0 ≤ D.ricci x v v) :
    ∃ (e : EuclideanSpace ℝ (Fin n) → M) (U : Set (EuclideanSpace ℝ (Fin n))),
      MeasurableSet U ∧ U ⊆ Metric.ball 0 R ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R) ∧ InjOn e U ∧
      g.volumeMeasure (g.ball p R \ (e '' U)) = 0 ∧ e '' U ⊆ g.ball p R ∧
      ∀ v ∈ U, ∀ a : ℝ, 0 < a → a ≤ 1 →
        a • v ∈ U ∧ g.pullbackVolumeDensity e v ≤ g.pullbackVolumeDensity e (a • v) ∧
        g.edist p (e v) = ENNReal.ofReal ‖v‖ ∧
        g.edist p (e (a • v)) = ENNReal.ofReal (a*‖v‖) ∧
        g.edist (e v) (e (a • v)) = ENNReal.ofReal ((1-a)*‖v‖) := by
  obtain ⟨L,e,hL,he,he0,hed,hgeo,hcut,hinj,_⟩ :=
    exists_precompact_polar_volume g p hn hR hcompact
  let S := localMinimizingSet (fun v => g.edist p (e v)) R
  let T := terminalRadialPoints S R
  let U := S \ T
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hS : MeasurableSet S := by
    apply measurableSet_localMinimizingSet
    change ContinuousOn (fun v => edist p (e v)) (Metric.ball 0 R)
    exact continuous_edist.continuousOn.comp
      (continuous_const.continuousOn.prodMk he.continuousOn) (fun _ _ => Set.mem_univ _)
  have hcover : e '' S = g.ball p R :=
    image_localMinimizingSet_eq_ball g p hR hcompact L e hL he0 hed (fun v hv => (hgeo v hv).1)
  have hnull : g.volumeMeasure (g.ball p R \ (e '' U)) = 0 := by
    refine measure_mono_null ?_ hcut
    rw [← hcover]
    rintro _ ⟨⟨v,hv,rfl⟩,hne⟩
    refine ⟨v,?_,rfl⟩
    by_contra ht
    exact hne ⟨v,⟨hv,ht⟩,rfl⟩
  have hmaps : e '' U ⊆ g.ball p R := hcover ▸ Set.image_mono (sdiff_subset : U ⊆ S)
  have hstar : ∀ v ∈ S, ∀ a : ℝ, 0 ≤ a → a ≤ 1 → a • v ∈ S := by
    intro v hv
    exact radial_minimizing_star g he hv
      (fun t ht => ((hgeo v hv.1).2 t ht).1) (fun t ht => ((hgeo v hv.1).2 t ht).2)
  refine ⟨e,U,hS.diff (measurableSet_terminalRadialPoints hS),fun _ hv => hv.1.1,
    he,hinj,hnull,hmaps,fun v hv a ha ha' => ?_⟩
  have hav : a • v ∈ U := smul_mem_sdiff_terminalRadialPoints hstar hv ha ha'
  have hd : g.edist p (e v) = ENNReal.ofReal ‖v‖ := hv.1.2
  have hd' : g.edist p (e (a • v)) = ENNReal.ofReal (a*‖v‖) := by
    have hdav : g.edist p (e (a • v)) = ENNReal.ofReal ‖a • v‖ := hav.1.2
    simpa only [norm_smul,Real.norm_of_nonneg ha.le] using hdav
  refine ⟨hav,?_,hd,hd',?_⟩
  · apply radial_density_smul (R := R) (g.pullbackVolumeDensity e) _ hv
      (mem_ball_zero_iff.mp hv.1.1) ha ha' hav
    intro θ
    have hc := g.antitoneOn_radialDensity_div_modelS D hn hR (le_refl 0)
      hL he he0 hed hgeo (by simpa only [mul_zero,neg_zero,zero_mul] using hRic) θ
    simpa only [RiemannianMetric.modelS_zero_curvature] using hc
  · have hseg : g.IsGeodesicOn (fun t : ℝ => e (t • v)) (Icc (0 : ℝ) 1) :=
      fun t ht => (hgeo v hv.1.1).1 t (hstar v hv.1 t ht.1 ht.2).1
    have hu := edist_le_of_geodesic_speed_Icc g hseg
      (fun t ht => ((hgeo v hv.1.1).2 t ht).1) (right_mem_Icc.mpr zero_le_one)
      (show a ∈ Icc (0 : ℝ) 1 from ⟨ha.le,ha'⟩)
    apply remaining_distance (p := p) (x := e v) (y := e (a • v)) ha.le ha'
      (norm_nonneg _) hd hd'
    change g.edist (e v) (e (a • v)) ≤ ENNReal.ofReal ((1-a)*‖v‖)
    simpa only [one_smul,abs_of_nonneg (sub_nonneg.mpr ha')] using hu

end KahlerRigidity.CheegerColding
