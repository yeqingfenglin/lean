import CheegerColding.WeightedGeometry
import CheegerColding.RawVolume

/-!
# Full support for any nonzero limit of finite multiples of volume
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

theorem MeasuredLimit.weighted_full_support
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (hw : ∀ i, w i ≠ ⊤) (H : MeasuredLimit L (fun i => w i • (M i).volume) μ)
    (hn : μ ≠ 0) : μ.IsOpenPosMeasure := by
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
  have hv := H.relative_comparison hc hp hb
  apply hv.full_support hp (o := o)
  exact lt_of_le_of_ne measureReal_nonneg (fun he => hn (hv.zero_of_unit_null
    (hp 1 zero_lt_one) he.symm))

end CheegerColding