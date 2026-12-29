import CheegerColding.AlmostEverywhereLines
import CheegerColding.LocalDoubling

/-!
# Local comparison and differentiation for scalar renormalizations of volume
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

universe u
variable {m : ℕ} {k : ℕ → ℝ} {K : ℝ}
    {X : ℕ → Type u} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {o z : Y} {μ : Measure Y} {L : PointedLimit o X p}
    {w : ℕ → ℝ≥0∞}

theorem MeasuredLimit.weighted_geometry
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (hw : ∀ i, w i ≠ ⊤) (H : MeasuredLimit L (fun i => w i • (M i).volume) μ) :
    IsUnifLocDoublingMeasure μ ∧ CompactRadialComparison (m+1) K μ ∧
    ∀ x : Y, ∀ r : ℝ, 0 < r → μ (sphere x r) = 0 := by
  let _ := H.regular
  let _ : ∀ i, ProperSpace (X i) := fun i => (M i).proper
  let _ : ∀ i, IsFiniteMeasureOnCompacts (w i • (M i).volume) := by
    intro i
    constructor
    intro A hA
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (hw i).lt_top hA.measure_lt_top
  have hc := continuous_modelVolume (m+1) (K^2)
  have hp (r : ℝ) (hr : 0 < r) := modelVolume_pos (n := m+1) (by omega) (sq_nonneg K) hr
  have hb := Eventually.of_forall (f := atTop) fun i => ((M i).bishop_gromov (hk i)).smul (w i)
  exact ⟨(H.relative_comparison hc hp hb).local_doubling (by omega),
    H.radial_contraction tendsto_const_nhds
      (Eventually.of_forall fun i => ((M i).radial_comparison.mono (hk i)).smul _),
    fun x _ hr => H.sphere_null hc hp hb x hr⟩

theorem unit_weight_ne_top (M : ∀ i, RicciModel m (k i) (X i)) (p : ∀ i, X i) (i : ℕ) :
    ((M i).volume (ball (p i) 1))⁻¹ ≠ ⊤ :=
  ENNReal.inv_ne_top.mpr (isOpen_ball.measure_pos _ (nonempty_ball.mpr zero_lt_one)).ne'

end CheegerColding
