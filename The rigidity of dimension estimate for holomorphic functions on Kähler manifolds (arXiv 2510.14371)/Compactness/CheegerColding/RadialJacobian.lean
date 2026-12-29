import CheegerColding.ModelContraction
import PoincareLib.Geometry.Riemannian.Comparison.Volume.Polar.Assembly
import PoincareLib.Geometry.Riemannian.Comparison.Volume.ModelBounds
import PoincareLib.Geometry.Riemannian.Comparison.Volume.Transverse.CutoffComparison

/-!
# Radial contraction in an exponential chart

For a precompact intrinsic ball with a Ricci lower bound, remove
the terminal minimizing vectors of a normalized radial exponential. Its
remaining domain covers the ball up to volume zero, is invariant under
positive contractions, and has controlled Cartesian volume density
along rays. All distances along the contraction are intrinsic.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Poincare.VolumeComparison Set MeasureTheory
open PoincareMT.RiemannianMetric (modelS self_le_modelS)
open scoped Manifold ContDiff Topology ENNReal Bundle

namespace CheegerColding

variable {n : ℕ}

/-- Compare the polar model with Euclidean powers before cancelling.
The exponential factor is uniform on the whole ball. -/
private theorem radial_density_smul {k R : ℝ} (hk : 0 ≤ k) {U : Set (EuclideanSpace ℝ (Fin n))}
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hρ : ∀ v, 0 ≤ ρ v)
    (h : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      AntitoneOn (fun r : ℝ =>
        (r ^ (n-1) * U.indicator ρ (r • (θ : EuclideanSpace ℝ (Fin n)))) /
          modelS (k^2) r ^ (n-1)) (Ioo 0 R))
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ U) (hR : ‖v‖ < R)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hav : a • v ∈ U) :
    ρ v ≤ (Real.exp (k*(1-a)*R))^(n-1) * ρ (a • v) := by
  classical
  have hR₀ := lt_of_le_of_lt (norm_nonneg v) hR
  have ha0 := sub_nonneg.mpr ha'
  by_cases hv0 : v = 0
  · rw [hv0,smul_zero]
    exact le_mul_of_one_le_left (hρ _)
      (one_le_pow₀ (Real.one_le_exp_iff.mpr (by positivity)))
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
  simp only [he,he',indicator_of_mem hv,indicator_of_mem hav] at hc
  have hp₁ := ht.trans_le (self_le_modelS (sq_nonneg k) ht.le)
  have hp₂ := hp.trans_le (self_le_modelS (sq_nonneg k) hp.le)
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hc
  have h₂ := model_contraction hk hp hR.le ha ha'
  have hh := calc
    ‖v‖^(n-1) * ρ v * modelS (k^2) (a*‖v‖)^(n-1) ≤
        (a*‖v‖)^(n-1) * ρ (a • v) * modelS (k^2) ‖v‖^(n-1) := hc
    _ = ‖v‖^(n-1) * ρ (a • v) * (a * modelS (k^2) ‖v‖)^(n-1) := by
      rw [mul_pow,mul_pow]; ring
    _ ≤ ‖v‖^(n-1) * ρ (a • v) * (modelS (k^2) (a*‖v‖)*Real.exp (k*(1-a)*R))^(n-1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos ha hp₂).le h₂ _)
        (mul_nonneg (by positivity) (hρ _))
  rw [mul_pow (modelS _ _)] at hh
  apply le_of_mul_le_mul_left _
    (show 0 < ‖v‖^(n-1) * modelS (k^2) (a*‖v‖)^(n-1) by positivity)
  linarith only [hh]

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
The local curvature lower bound gives a uniform density ratio along
the radial contractions, with the correction tending to one at time one. -/
theorem exists_radial_chart_sharp (g : RiemannianMetric n M) (p : M) (hn : 1 ≤ n)
    {R : ℝ} (hR : 0 < R) (hcompact : IsCompact (closure (g.ball p R)))
    (D : LeviCivitaData g) {k : ℝ} (hk : 0 ≤ k)
    (hRic : ∀ x ∈ g.ball p R, ∀ v : TangentSpace (𝓡 n) x,
      -(((n:ℝ)-1) * k^2) * g.inner x v v ≤ D.ricci x v v) :
    ∃ (e : EuclideanSpace ℝ (Fin n) → M) (U : Set (EuclideanSpace ℝ (Fin n))),
      MeasurableSet U ∧ U ⊆ Metric.ball 0 R ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R) ∧ InjOn e U ∧
      g.volumeMeasure (g.ball p R \ (e '' U)) = 0 ∧ e '' U ⊆ g.ball p R ∧
      ∀ v ∈ U, ∀ a : ℝ, 0 < a → a ≤ 1 →
        a • v ∈ U ∧ g.pullbackVolumeDensity e v ≤
          (Real.exp (k*(1-a)*R))^(n-1) * g.pullbackVolumeDensity e (a • v) ∧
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
  · apply radial_density_smul (R := R) hk (g.pullbackVolumeDensity e)
      (fun _ => Real.sqrt_nonneg _) _ hv
      (mem_ball_zero_iff.mp hv.1.1) ha ha' hav
    intro θ
    exact g.antitoneOn_radialDensity_div_modelS D hn hR (sq_nonneg k)
      hL he he0 hed hgeo hRic θ
  · have hseg : g.IsGeodesicOn (fun t : ℝ => e (t • v)) (Icc (0 : ℝ) 1) :=
      fun t ht => (hgeo v hv.1.1).1 t (hstar v hv.1 t ht.1 ht.2).1
    have hu := edist_le_of_geodesic_speed_Icc g hseg
      (fun t ht => ((hgeo v hv.1.1).2 t ht).1) (right_mem_Icc.mpr zero_le_one)
      (show a ∈ Icc (0 : ℝ) 1 from ⟨ha.le,ha'⟩)
    apply remaining_distance (p := p) (x := e v) (y := e (a • v)) ha.le ha'
      (norm_nonneg _) hd hd'
    change g.edist (e v) (e (a • v)) ≤ ENNReal.ofReal ((1-a)*‖v‖)
    simpa only [one_smul,abs_of_nonneg (sub_nonneg.mpr ha')] using hu

/-- A full-volume, injective, radially stable parametrization of a ball.
The local curvature lower bound gives a uniform density ratio along
the radial contractions. -/
theorem exists_radial_chart (g : RiemannianMetric n M) (p : M) (hn : 1 ≤ n)
    {R : ℝ} (hR : 0 < R) (hcompact : IsCompact (closure (g.ball p R)))
    (D : LeviCivitaData g) {k : ℝ} (hk : 0 ≤ k)
    (hRic : ∀ x ∈ g.ball p R, ∀ v : TangentSpace (𝓡 n) x,
      -(((n:ℝ)-1) * k^2) * g.inner x v v ≤ D.ricci x v v) :
    ∃ (e : EuclideanSpace ℝ (Fin n) → M) (U : Set (EuclideanSpace ℝ (Fin n))),
      MeasurableSet U ∧ U ⊆ Metric.ball 0 R ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R) ∧ InjOn e U ∧
      g.volumeMeasure (g.ball p R \ (e '' U)) = 0 ∧ e '' U ⊆ g.ball p R ∧
      ∀ v ∈ U, ∀ a : ℝ, 0 < a → a ≤ 1 →
        a • v ∈ U ∧ g.pullbackVolumeDensity e v ≤
          (Real.exp (k*R))^(n-1) * g.pullbackVolumeDensity e (a • v) ∧
        g.edist p (e v) = ENNReal.ofReal ‖v‖ ∧
        g.edist p (e (a • v)) = ENNReal.ofReal (a*‖v‖) ∧
        g.edist (e v) (e (a • v)) = ENNReal.ofReal ((1-a)*‖v‖) := by
  obtain ⟨e,U,hU,hu,he,hinj,hnull,hmaps,hshrink⟩ :=
    exists_radial_chart_sharp g p hn hR hcompact D hk hRic
  refine ⟨e,U,hU,hu,he,hinj,hnull,hmaps,?_⟩
  intro v hv a ha ha'
  obtain ⟨hav,hj,hh⟩ := hshrink v hv a ha ha'
  refine ⟨hav,hj.trans ?_,hh⟩
  have hle := mul_le_of_le_one_right hk (sub_le_self 1 ha.le)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hle hR.le)) _) (Real.sqrt_nonneg _)

end CheegerColding
