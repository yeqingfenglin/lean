import CheegerColding.DensityUnique
import CheegerColding.RegularTangent

/-!
# Uniqueness of ordinary volume in the noncollapsed case

The metric normalization is intrinsic. The two sequences can live in
different universes and need no common curvature parameter.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

variable {m : ℕ} {k : ℕ → ℝ} {K : ℝ}
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
  {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {o z : Y} {μ : Measure Y} {L : PointedLimit o X p}

/-- Unit density is expressed with closed balls for use in differentiation. -/
def HasUnitDensity (n : ℕ) {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] (μ : Measure Y) :
    Prop :=
  ∀ᵐ x ∂μ, Tendsto (fun r => μ.real (closedBall x r) / (euclideanUnitBallVolume n * r^n))
    (𝓝[>] 0) (𝓝 1)

theorem MeasuredLimit.unit_density [μ.IsOpenPosMeasure] (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (H : MeasuredLimit L (fun i => (M i).volume) μ) : HasUnitDensity (m+1) μ := by
  let _ : ∀ i, ProperSpace (X i) := fun i => (M i).proper
  filter_upwards [H.ae_unit_density hm M hk] with x hx
  apply hx.2.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have he := H.closedBall_eq (continuous_modelVolume (m+1) (K^2))
    (fun _ ht => modelVolume_pos (by omega) (sq_nonneg K) ht)
    (Eventually.of_forall fun i => (M i).bishop_gromov (hk i)) x hr
  rw [Measure.real,Measure.real,he]

theorem MeasuredLimit.hausdorff_equivalent [μ.IsOpenPosMeasure]
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (H : MeasuredLimit L (fun i => (M i).volume) μ) :
    μ ≪ μH[((m+1:ℕ):ℝ)] ∧ (μH[((m+1:ℕ):ℝ)] : Measure Y) ≪ μ := by
  let _ := H.regular
  obtain ⟨hc,hu⟩ := H.ordinary_bounds M hk
  have ho : 0 < μ.real (ball o 1) :=
    ENNReal.toReal_pos (isOpen_ball.measure_ne_zero μ (nonempty_ball.mpr zero_lt_one))
      measure_ball_lt_top.ne
  exact ⟨absolutelyContinuous_of_model_upper (by omega) hu,
    (hc.hausdorff_control (by omega) ho).2.1⟩

theorem MeasuredLimit.ordinary_unique [μ.IsOpenPosMeasure]
    {Z : ℕ → Type*} [∀ i, MetricSpace (Z i)] [∀ i, MeasurableSpace (Z i)]
    [∀ i, BorelSpace (Z i)] {q : ∀ i, Z i} {P : PointedLimit z Z q}
    {l : ℕ → ℝ} {C : ℝ} {ν : Measure Y} [ν.IsOpenPosMeasure]
    (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (H : MeasuredLimit L (fun i => (M i).volume) μ)
    (N : ∀ i, RicciModel m (l i) (Z i)) (hl : ∀ i, l i ≤ C)
    (G : MeasuredLimit P (fun i => (N i).volume) ν) : ν = μ := by
  let _ := H.regular
  let _ := G.regular
  let _ := (H.ordinary_bounds M hk).1.local_doubling (by omega)
  obtain ⟨hμ,hμ'⟩ := H.hausdorff_equivalent M hk
  obtain ⟨hν,hν'⟩ := G.hausdorff_equivalent N hl
  exact eq_of_unit_density (V := fun r => euclideanUnitBallVolume (m+1) * r^(m+1))
    (fun _ hr => mul_pos (euclideanUnitBallVolume_pos _) (pow_pos hr _)) (hν.trans hμ')
    (H.unit_density hm M hk) ((hμ.trans hν').ae_le (G.unit_density hm N hl))

end CheegerColding
