import CheegerColding.LocalDoubling
import CheegerColding.Rescaling

/-!
# Approximating marked points in tangents by points of a prescribed set

Taking the closure first avoids a measurability assumption on the set.
For a good point the assertion holds simultaneously for all tangents.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] {S : Set Y} {x : Y}

def DenseInTangents (S : Set Y) (x : Y) : Prop :=
  ∀ (T : Type) [MetricSpace T] (v : T) (A : TangentAt x v) (w : T),
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      ∃ y ∈ S, dist (⟨y⟩ : Rescaling Y (A.scale i)) (A.limit.sample i w) ≤ δ

theorem ae_denseInTangents [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [IsFiniteMeasureOnCompacts μ] [IsUnifLocDoublingMeasure μ]
    (S : Set Y) : ∀ᵐ x ∂μ, x ∈ S → DenseInTangents S x := by
  filter_upwards [ae_nearby_mem (μ := μ) (isClosed_closure (s := S)).measurableSet]
    with x hx hxs
  intro T _ v A w δ hδ
  let b (i : ℕ) := (A.limit.sample i w).val
  let ρ (i : ℕ) := δ/2 * (A.scale i).val
  have hp (i : ℕ) : 0 < ρ i := mul_pos (half_pos hδ) (A.scale i).property
  have ht : Tendsto ρ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using A.vanishes.const_mul (δ/2)) (Eventually.of_forall hp)
  have hb : ∀ᶠ i in atTop, dist (b i) x ≤ ((dist w v+1)/(δ/2))*ρ i := by
    filter_upwards [(A.limit.dist_tendsto w v).eventually
      (gt_mem_nhds (lt_add_one (dist w v)))] with i hi
    rw [A.limit.base,Rescaling.dist_eq] at hi
    unfold ρ
    rw [← mul_assoc,div_mul_cancel₀ _ (half_pos hδ).ne']
    exact (div_lt_iff₀ (A.scale i).property).mp hi |>.le
  filter_upwards [hx (subset_closure hxs) b ρ ht _ hb] with i hi
  obtain ⟨z,hz,hz'⟩ := hi
  obtain ⟨y,hy,hy'⟩ := Metric.mem_closure_iff.mp hz _ (hp i)
  refine ⟨y,hy,(div_le_iff₀ (A.scale i).property).mpr ?_⟩
  change dist y (b i) ≤ _
  unfold ρ at hy' hz'
  linarith only [hy',hz',dist_triangle y z (b i),dist_comm y z]

end CheegerColding