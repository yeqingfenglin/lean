import Applications.ConePotentialImprove
import Applications.ConePotentialMoving

/-!
# Sharp radial potentials on manifolds with maximal volume growth

At a fixed center the approximation holds at every sufficiently large
scale. At a varying center a radius comparable to any prescribed scale
is enough. Both constructions use the same improvement theorem.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Filter MeasureTheory Metric
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure

open _root_.CheegerColding.ConePotential

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)


/-- The sharp approximation holds on all sufficiently large balls about
a fixed base point. -/
theorem sharp_cone_potential_of_volume
    (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hvol : MaximalVolumeGrowth g.volumeMeasure n) (q : X) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∃ u, Sharp K q R δ u := by
  let M := coneModel K hc hd hb
  have hv := (_root_.CheegerColding.BlowDown.maximalVolumeGrowth_iff M q hdim).mp hvol
  obtain ⟨η,hη,he⟩ := sharp_of_radial K hc hd hb hm hδ
  have ht : Tendsto (fun R : ℝ => 48*R) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_radial M hm hv hη)]
    with R hR h using he q R hR h

/-- A uniform lower bound for the size of a usable ball. -/
theorem sharp_cone_scales_of_volume
    (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hvol : MaximalVolumeGrowth g.volumeMeasure n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : X) (R : ℝ), 0 < R →
      ∃ s ∈ Set.Icc (c*R) R, ∃ u, Sharp K q s δ u := by
  let M := coneModel K hc hd hb
  let p : X := Classical.choice (inferInstance : Nonempty X)
  have hv := (_root_.CheegerColding.BlowDown.maximalVolumeGrowth_iff M p hdim).mp hvol
  have hl (q : X) (R : ℝ) (hR : 0 < R) :
      _root_.CheegerColding.BlowDown.asymptoticRatio M p ≤
      _root_.CheegerColding.BlowDown.ratio M q R := by
    rw [_root_.CheegerColding.BlowDown.asymptoticRatio_eq M p q]
    exact _root_.CheegerColding.BlowDown.asymptoticRatio_le M q hR
  obtain ⟨η,hη,he⟩ := sharp_of_radial K hc hd hb hm hδ
  obtain ⟨c,hc',h⟩ := radial_scales M hm hv hl hη
  refine ⟨c,hc',?_⟩
  intro q R hR
  obtain ⟨s,hs,hu⟩ := h q (48*R) (by positivity)
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs.1
  refine ⟨s/48,⟨by linarith only [hs.1],by linarith only [hs.2]⟩,he q _ (by positivity) ?_⟩
  rwa [mul_div_cancel₀ _ (by norm_num : (48:ℝ) ≠ 0)]

variable [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {p : X}

theorem sharp_cone_potential
    (ha : K.AtlasCompatible n) (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) (q : X) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∃ u, Sharp K q R δ u := by
  let _ := noncompact_of_threshold hsize
  exact K.sharp_cone_potential_of_volume hm hdim hc hd hb
    (K.maximal_volume_growth ha hm hdim hc hd hb hsize) q hδ

theorem sharp_cone_scales
    (ha : K.AtlasCompatible n) (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : X) (R : ℝ), 0 < R →
      ∃ s ∈ Set.Icc (c*R) R, ∃ u, Sharp K q s δ u := by
  let _ := noncompact_of_threshold hsize
  exact K.sharp_cone_scales_of_volume hm hdim hc hd hb
    (K.maximal_volume_growth ha hm hdim hc hd hb hsize) hδ

theorem strict_cone_potential
    (ha : K.AtlasCompatible n) (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) (q : X) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ R : ℝ in atTop,
      ∃ u : X → ℝ, ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ u ∧
        (∀ x ∈ ball q R, ∀ v, g.inner x v v ≤ K.planeTrace u x v) ∧
        (∀ x ∈ ball q R, |u x - (dist q x)^2/2| ≤ δ*R^2) := by
  intro δ hδ
  filter_upwards [K.sharp_cone_potential ha hm hdim hc hd hb hsize q (lt_min hδ one_pos)]
    with R h
  obtain ⟨u,hu⟩ := h
  refine ⟨u,hu.smooth,?_,fun x hx => (hu.value x hx).trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))⟩
  intro x hx v
  have hn : 0 ≤ g.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    exact (g.pos x v hv).le
  exact (le_mul_of_one_le_left hn (by linarith only [min_le_right δ (1:ℝ)])).trans
    (hu.levi x hx v)

end KahlerRigidity.Liu.ParallelComplexStructure
