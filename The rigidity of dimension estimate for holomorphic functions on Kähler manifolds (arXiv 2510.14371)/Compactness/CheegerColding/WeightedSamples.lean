import CheegerColding.UniformBalls
import CheegerColding.TangentVolume

/-!
# A single weighted smooth approximation for all balls in a tangent

Choose the accuracy in the unscaled spaces to be smaller than a
vanishing multiple of the scale to the dimension. The same diagonal
works for all centers and all positive radii. The initial scalar
weights may depend on the index and can be unbounded.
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
    {T : Type*} [MetricSpace T] {v : T}

/-- A blow-up along a sequence of varying centers. -/
structure MovingBlowup {Y T : Type*} [MetricSpace Y] [MetricSpace T] (z : ℕ → Y) (v : T) where
  scale : ℕ → Ioi (0:ℝ)
  vanishes : Tendsto (fun i => (scale i).val) atTop (𝓝 0)
  limit : PointedLimit v (fun i => Rescaling Y (scale i)) (fun i => ⟨z i⟩)

omit [MeasurableSpace Y] [BorelSpace Y] [ProperSpace Y] in
theorem MovingBlowup.sample_bound {x : ℕ → Y} (A : MovingBlowup x v) (w : T) :
    ∀ᶠ i in atTop, dist (A.limit.sample i w).val (x i) ≤ (dist w v + 1)*(A.scale i).val := by
  filter_upwards [(A.limit.dist_tendsto w v).eventually (gt_mem_nhds (lt_add_one _))] with i hi
  rw [A.limit.base,Rescaling.dist_eq] at hi
  exact (div_le_iff₀ (A.scale i).property).mp hi.le

theorem MovingBlowup.smooth_weighted_samples {x : ℕ → Y} (A : MovingBlowup x v)
    (M : ∀ j, RicciModel m (k j) (X j)) (hk : ∀ i, k i ≤ K)
    (c : ℕ → ℝ≥0∞) (hc : ∀ i, c i ≠ ∞)
    (H : MeasuredLimit L (fun i => c i • (M i).volume) μ) :
    ∃ (Z : ℕ → Type u) (_ : ∀ i, MetricSpace (Z i)) (_ : ∀ i, MeasurableSpace (Z i))
        (_ : ∀ i, BorelSpace (Z i)) (q : ∀ i, Z i)
        (κ : ℕ → ℝ) (N : ∀ i, RicciModel m (κ i) (Z i)),
      Tendsto κ atTop (𝓝 0) ∧ ∃ (P : PointedLimit v Z q) (j : ℕ → ℕ), ∀ w : T, ∀ R : ℝ, 0 < R →
        Tendsto (fun i => dist ((c (j i)).toReal * (N i).volume.real (ball (P.sample i w) R))
          (μ.real (ball (A.limit.sample i w).val (R*(A.scale i).val)) / (A.scale i).val^(m+1)))
          atTop (𝓝 0) := by
  let r := A.scale
  let ρ (i : ℕ) := (r i).val
  have hr (i : ℕ) : 0 < ρ i := (r i).property
  have ht : Tendsto ρ atTop (𝓝 0) := A.vanishes
  let _ : ∀ i, ProperSpace (X i) := fun i => (M i).proper
  let _ : ∀ i, IsFiniteMeasureOnCompacts (c i • (M i).volume) := by
    intro i
    constructor
    intro A hA
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (hc i).lt_top hA.measure_lt_top
  have hb := Eventually.of_forall (f := atTop) fun i => ((M i).bishop_gromov (hk i)).smul (c i)
  have hP (i : ℕ) := H.uniform_balls (continuous_modelVolume (m+1) (K^2))
    (fun _ hs => modelVolume_pos (by omega) (sq_nonneg K) hs) hb (x i) 1
    (b := 1) (pow_pos (hr i) 2) (mul_pos (hr i) (pow_pos (hr i) (m+1)))
  choose Z dZ bZ hZ N e he heV using fun i j => (M j).exists_volume_rescaling (r i)
  let _ : ∀ i j, MetricSpace (Z i j) := dZ
  let _ : ∀ i j, MeasurableSpace (Z i j) := bZ
  let _ : ∀ i j, BorelSpace (Z i j) := hZ
  let q (i j : ℕ) := e i j (L.sample j (x i))
  let B (i : ℕ) : PointedLimit (⟨x i⟩ : Rescaling Y (r i)) (Z i) (q i) :=
    (L.recenter (x i)).scaleEquiv (r i) (e i) (he i)
  obtain ⟨j,hj,P,hB⟩ := A.limit.diagonal_with_sample B hP
  refine ⟨(fun i => Z i (j i)),fun i => dZ i (j i),fun i => bZ i (j i),fun i => hZ i (j i),
    fun i => q i (j i),fun i => k (j i)*ρ i,fun i => N i (j i),?_,P,j,?_⟩
  · have hupper : Tendsto (fun i => K*ρ i) atTop (𝓝 0) := by simpa using ht.const_mul K
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun i => (N i (j i)).nonneg) (fun i => mul_le_mul_of_nonneg_right (hk _) (hr i).le)
  · intro w R hR
    have h₁ : Tendsto (fun i => (dist w v + 1)*ρ i) atTop (𝓝 0) := by
      simpa using ht.const_mul (dist w v + 1)
    have h₂ : Tendsto (fun i => R*ρ i) atTop (𝓝 0) := by simpa using ht.const_mul R
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
    filter_upwards [A.sample_bound w,h₁.eventually (gt_mem_nhds zero_lt_one),
      h₂.eventually (gt_mem_nhds zero_lt_one),ht.eventually (gt_mem_nhds hR)] with i hi h₁i h₂i hri
    have hm : R*ρ i ∈ Icc (ρ i ^ 2) 1 :=
      ⟨by rw [sq]; exact mul_le_mul_of_nonneg_right hri.le (hr i).le,h₂i.le⟩
    have he := hj i _ (mem_closedBall.mpr (hi.trans h₁i.le)) _ hm
    rw [hB]
    change dist ((c (j i)).toReal * (N i (j i)).volume.real
      (ball (e i (j i) (L.sample (j i) (A.limit.sample i w).val)) R))
      (μ.real (ball (A.limit.sample i w).val (R*ρ i)) / ρ i^(m+1)) ≤ ρ i
    rw [heV,← mul_div_assoc,Real.dist_eq,← sub_div,abs_div,abs_of_pos (pow_pos (hr i) _),div_le_iff₀ (pow_pos (hr i) _)]
    rw [Real.dist_eq,Measure.real,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul] at he
    exact he.le

omit [MeasurableSpace Y] [BorelSpace Y] [ProperSpace Y] in
theorem TangentAt.sample_bound (A : TangentAt z v) (w : T) :
    ∀ᶠ i in atTop, dist (A.limit.sample i w).val z ≤ (dist w v + 1)*(A.scale i).val :=
  MovingBlowup.sample_bound (x := fun _ => z) (v := v) ⟨A.scale,A.vanishes,A.limit⟩ w

theorem TangentAt.smooth_weighted_samples (A : TangentAt z v)
    (M : ∀ j, RicciModel m (k j) (X j)) (hk : ∀ i, k i ≤ K)
    (c : ℕ → ℝ≥0∞) (hc : ∀ i, c i ≠ ∞)
    (H : MeasuredLimit L (fun i => c i • (M i).volume) μ) :
    ∃ (Z : ℕ → Type u) (_ : ∀ i, MetricSpace (Z i)) (_ : ∀ i, MeasurableSpace (Z i))
        (_ : ∀ i, BorelSpace (Z i)) (q : ∀ i, Z i)
        (κ : ℕ → ℝ) (N : ∀ i, RicciModel m (κ i) (Z i)),
      Tendsto κ atTop (𝓝 0) ∧ ∃ (P : PointedLimit v Z q) (j : ℕ → ℕ), ∀ w : T, ∀ R : ℝ, 0 < R →
        Tendsto (fun i => dist ((c (j i)).toReal * (N i).volume.real (ball (P.sample i w) R))
          (μ.real (ball (A.limit.sample i w).val (R*(A.scale i).val)) / (A.scale i).val^(m+1)))
          atTop (𝓝 0) :=
  MovingBlowup.smooth_weighted_samples (x := fun _ => z) (v := v)
    ⟨A.scale,A.vanishes,A.limit⟩ M hk c hc H

end CheegerColding