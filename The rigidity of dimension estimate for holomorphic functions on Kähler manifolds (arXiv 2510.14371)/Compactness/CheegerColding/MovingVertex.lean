import CheegerColding.MovingBlowup
import CheegerColding.MetricTangentCone

/-!
# Recognizing vertices in a moving blow-up

The volume hypothesis is imposed on marked points. They need not be
the samples chosen by pointed convergence. The displacement between
a mark and its sample is absorbed by changing the radii.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] {μ : Measure Y}
  {n : ℕ} {ρ : ℕ → ℝ} {c : ℝ} {a b : ℕ → Y}

def PowerAtScales (n : ℕ) (μ : Measure Y) (a : ℕ → Y) (ρ : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 R) →
    Tendsto (fun i => μ.real (ball (a i) (s i * ρ i)) / ρ i ^ n) atTop (𝓝 (c * R^n))

theorem PowerAtScales.of_uniform (hr : ∀ i, 0 < ρ i)
    {η t : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) (ht : Tendsto t atTop atTop)
    (h : ∀ i, ∀ r : ℝ, 0 < r → r ≤ t i * ρ i →
      |μ.real (ball (a i) r) / r^n - c| ≤ η i) : PowerAtScales n μ a ρ c := by
  intro R hR s hs
  have hev := hs.eventually (lt_mem_nhds hR)
  have hl : Tendsto (fun i => μ.real (ball (a i) (s i * ρ i)) / (s i * ρ i)^n) atTop (𝓝 c) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hev,hs.eventually (gt_mem_nhds (lt_add_one R)),
      ht.eventually (eventually_ge_atTop (R+1)),hη.eventually (gt_mem_nhds hε)] with i hi hu ht' hi'
    rw [Real.dist_eq]
    exact (h i _ (mul_pos hi (hr i))
      (mul_le_mul_of_nonneg_right (hu.le.trans ht') (hr i).le)).trans_lt hi'
  refine (hl.mul (hs.pow n)).congr' ?_
  filter_upwards [hev] with i hi
  simp only [mul_pow]
  have hi' := hr i
  field_simp

variable [ProperSpace Y]

theorem PowerAtScales.near [IsFiniteMeasureOnCompacts μ] (h : PowerAtScales n μ a ρ c)
    (hr : ∀ i, 0 < ρ i) (hb : Tendsto (fun i => dist (a i) (b i) / ρ i) atTop (𝓝 0))
    {R : ℝ} (hR : 0 < R) :
    Tendsto (fun i => μ.real (ball (b i) (R * ρ i)) / ρ i ^ n) atTop (𝓝 (c * R^n)) := by
  have hl := hb.const_sub R
  have hu := hb.const_add R
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (h R hR _ hl) (h R hR _ hu)
  · intro i
    apply div_le_div_of_nonneg_right _ (pow_nonneg (hr i).le _)
    apply measureReal_mono _ measure_ball_lt_top.ne
    apply ball_subset_ball'
    rw [sub_mul,div_mul_cancel₀ _ (hr i).ne']
    linarith only [dist_comm (a i) (b i)]
  · intro i
    apply div_le_div_of_nonneg_right _ (pow_nonneg (hr i).le _)
    apply measureReal_mono _ measure_ball_lt_top.ne
    apply ball_subset_ball'
    rw [add_mul,div_mul_cancel₀ _ (hr i).ne']
    linarith only [dist_comm (a i) (b i)]

variable [BorelSpace Y] {X : ℕ → Type*}
  [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
  {m : ℕ} {k : ℕ → ℝ} {K : ℝ} {p : ∀ i, X i} {o : Y} {L : PointedLimit o X p}
  {T : Type*} [MetricSpace T] [ProperSpace T] {v w : T} {z : ℕ → Y}

theorem MovingBlowup.vertex (A : MovingBlowup z v)
    (hm : 0 < m) (M : ∀ j, RicciModel m (k j) (X j)) (hk : ∀ i, k i ≤ K)
    (H : MeasuredLimit L (fun i => (M i).volume) μ)
    (hc : 0 < c) (h : PowerAtScales (m+1) μ a (fun i => (A.scale i).val) c)
    (ha : Tendsto (fun i => dist (⟨a i⟩ : Rescaling Y (A.scale i)) (A.limit.sample i w))
      atTop (𝓝 0)) : RadialCone w := by
  let _ := H.regular
  obtain ⟨Z,d,b,hb,q,κ,N,hκ,P,j,ht⟩ := A.smooth_weighted_samples M hk
    (fun _ => 1) (fun _ => ENNReal.one_ne_top) (by simpa only [one_smul] using H)
  apply (P.recenter w).volume_cone_rigidity hm N hκ (w := fun _ => 1) (fun _ => zero_lt_one) hc
  intro R hR
  have hv := h.near (fun i => (A.scale i).property) (b := fun i => (A.limit.sample i w).val) ha hR
  apply hv.congr_dist
  simpa only [ENNReal.toReal_one,dist_comm] using ht w R hR

end CheegerColding