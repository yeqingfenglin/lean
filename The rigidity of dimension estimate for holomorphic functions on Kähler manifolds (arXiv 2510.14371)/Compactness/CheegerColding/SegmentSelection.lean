import CheegerColding.SegmentInequality

/-!
# Choosing a minimizing segment with small arclength integral

A strict bound on the total cost yields a pair of endpoints below the
prescribed threshold, even after excluding a null set depending on the
first endpoint. In the geometric application we exclude all endpoints
where interpolation might not be unique.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CheegerColding

open MeasureTheory Metric Set PoincareMT
open scoped Manifold ContDiff Bundle ENNReal

/-- Selection by averaging. Neither a measurable choice of exceptional
sets nor joint measurability of the additional predicate is needed. -/
theorem exists_pair_of_lintegral_lt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {P : X → X → Prop} (hp : ∀ x ∈ A, ∀ᵐ y ∂μ.restrict B, P x y)
    {F : X → X → ℝ≥0∞} {ε : ℝ≥0∞}
    (ht : (∫⁻ x in A, ∫⁻ y in B, F x y ∂μ ∂μ) < μ A * μ B * ε) :
    ∃ x ∈ A, ∃ y ∈ B, P x y ∧ F x y < ε := by
  by_contra h
  apply ht.not_ge
  calc
    μ A * μ B * ε = ∫⁻ _ in A, ∫⁻ _ in B, ε ∂μ ∂μ := by
      rw [setLIntegral_const, setLIntegral_const]
      ac_rfl
    _ ≤ _ := by
      apply setLIntegral_mono' hA
      intro x hx
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hB, hp x hx] with y hy hxy
      exact le_of_not_gt fun hlt => h ⟨x, hx, y, hy, hxy, hlt⟩

variable {X : Type*} [MetricSpace X] {x y : X} {f : X → ℝ≥0∞}
  {A B : Set X} {ε : ℝ≥0∞}

/-- Every nontrivial interpolation fraction has at most one realization. -/
def UniqueInterpolation (x y : X) : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 → ∀ z w : X,
    dist x z = t * dist x y → dist z y = (1-t) * dist x y →
    dist x w = t * dist x y → dist w y = (1-t) * dist x y → z = w

theorem exists_good_segment_of_lintegral_lt [MeasurableSpace X] {μ : Measure X}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hu : ∀ x ∈ A, ∀ᵐ y ∂μ.restrict B, UniqueInterpolation x y)
    (ht : (∫⁻ x in A, ∫⁻ y in B, segmentIntegral f x y ∂μ ∂μ) < μ A * μ B * ε) :
    ∃ x ∈ A, ∃ y ∈ B, UniqueInterpolation x y ∧ segmentIntegral f x y < ε :=
  exists_pair_of_lintegral_lt hA hB hu ht

theorem segmentIntegral_mono {g : X → ℝ≥0∞} (h : ∀ z, f z ≤ g z) (x y : X) :
    segmentIntegral f x y ≤ segmentIntegral g x y := by
  unfold segmentIntegral
  apply mul_le_mul_right
  apply lintegral_mono
  intro t
  exact le_iInf fun z => le_iInf fun h₁ => le_iInf fun h₂ =>
    (segmentMinimum_le f h₁ h₂).trans (h z)

variable {n : ℕ} [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X}

/-- At the selected endpoints one smooth minimizing geodesic realizes
the integral simultaneously for every integrand. -/
theorem UniqueInterpolation.exists_geodesic (hu : UniqueInterpolation x y)
    (hc : MetricComplete g) (hd : ∀ a b, dist a b = (g.edist a b).toReal) :
    ∃ η : ℝ, 0 < η ∧ ∃ σ : ℝ → X, g.IsGeodesicOn σ (Ioo (-η) (1+η)) ∧
      σ 0 = x ∧ σ 1 = y ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (σ s) (σ t) = dist s t * dist x y) ∧
      ∀ w : X → ℝ≥0∞, segmentIntegral w x y =
        ENNReal.ofReal (dist x y) * ∫⁻ t in Ioo (0 : ℝ) 1, w (σ t) ∂volume := by
  obtain ⟨η, hη, σ, hgeo, h0, h1, hmin⟩ :=
    g.exists_minimizing_geodesic_of_metricComplete hc x y
  have hdσ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (σ s) (σ t) = dist s t * dist x y := by
    rw [hd, hmin s hs t ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      Real.dist_eq, hd]
  refine ⟨η, hη, σ, hgeo, h0, h1, hdσ, ?_⟩
  intro w
  unfold segmentIntegral
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hl := hdσ 0 ⟨le_rfl, zero_le_one⟩ t ⟨ht.1.le, ht.2.le⟩
  have hr := hdσ t ⟨ht.1.le, ht.2.le⟩ 1 ⟨zero_le_one, le_rfl⟩
  rw [h0, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht.1.le] at hl
  rw [h1, dist_comm t, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.2.le)] at hr
  exact segmentMinimum_eq w hl hr (hu t ht.1 ht.2)

variable [MeasurableSpace X] [BorelSpace X] {o : X} {k R : ℝ}

/-- A strict average-cost estimate supplies endpoints with unique
interpolation and arclength cost below ε. -/
theorem exists_good_segment (D : LeviCivitaData g) (hn : 1 ≤ n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hk : 0 ≤ k) (hR : 0 < R)
    (hric : ∀ x ∈ ball o (3*R), ∀ v : TangentSpace (𝓡 n) x,
      -(((n:ℝ)-1) * k^2) * g.inner x v v ≤ D.ricci x v v)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (ha : A ⊆ ball o R) (hb : B ⊆ ball o R)
    (hf : Continuous f)
    (hsmall : ENNReal.ofReal R * (g.volumeMeasure A + g.volumeMeasure B) *
      segmentConstant n k R * (∫⁻ z in ball o (3*R), f z ∂g.volumeMeasure) <
      g.volumeMeasure A * g.volumeMeasure B * ε) :
    ∃ x ∈ A, ∃ y ∈ B, UniqueInterpolation x y ∧ segmentIntegral f x y < ε := by
  refine exists_good_segment_of_lintegral_lt hA hB ?_
    ((segment_inequality D hn hc hd hk hR hric hA hB ha hb hf).trans_lt hsmall)
  intro x hx
  have hsub : B ⊆ ball x (2*R) := by
    intro y hy
    apply mem_ball.mpr
    linarith only [dist_triangle y o x, dist_comm o x, mem_ball.mp (ha hx), mem_ball.mp (hb hy)]
  exact ae_restrict_of_ae_restrict_of_subset hsub (ae_unique_segment g hn hc hd x _ (by positivity))

/-- A single pair works for every function in the finite family. -/
theorem exists_good_segment_family (D : LeviCivitaData g) (hn : 1 ≤ n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hk : 0 ≤ k) (hR : 0 < R)
    (hric : ∀ x ∈ ball o (3*R), ∀ v : TangentSpace (𝓡 n) x,
      -(((n:ℝ)-1) * k^2) * g.inner x v v ≤ D.ricci x v v)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (ha : A ⊆ ball o R) (hb : B ⊆ ball o R)
    {ι : Type*} (s : Finset ι) (F : ι → X → ℝ≥0∞) (hf : ∀ j ∈ s, Continuous (F j))
    (hsmall : ENNReal.ofReal R * (g.volumeMeasure A + g.volumeMeasure B) *
      segmentConstant n k R * (∑ j ∈ s, ∫⁻ z in ball o (3*R), F j z ∂g.volumeMeasure) <
      g.volumeMeasure A * g.volumeMeasure B * ε) :
    ∃ x ∈ A, ∃ y ∈ B, UniqueInterpolation x y ∧
      ∀ j ∈ s, segmentIntegral (F j) x y < ε := by
  have hsum : Continuous (fun z => ∑ j ∈ s, F j z) := continuous_finsetSum s hf
  rw [← lintegral_finsetSum s (fun j hj => (hf j hj).measurable)] at hsmall
  obtain ⟨x, hx, y, hy, hu, hxy⟩ :=
    exists_good_segment D hn hc hd hk hR hric hA hB ha hb hsum hsmall
  refine ⟨x, hx, y, hy, hu, fun j hj => ?_⟩
  exact (segmentIntegral_mono (f := F j)
    (fun z => Finset.single_le_sum (f := fun i => F i z) (fun _ _ => zero_le) hj) x y).trans_lt hxy

end CheegerColding
