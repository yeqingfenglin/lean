import CheegerColding.VolumePowers
import Mathlib.Topology.Order.Monotone

/-!
# Volume density and diagonal choice of scales

For a noncollapsed limiting measure the normalized density exists at
every point. On a sequence of prescribed scales, comparison reduces
the choice of smooth approximations to two tests per scale.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
  {μ : Measure Y} {n : ℕ} {K : ℝ}

def volumeRatio (n : ℕ) (K : ℝ) (μ : Measure Y) (x : Y) (r : ℝ) : ℝ :=
  μ.real (ball x r) / modelVolume n (K^2) r

theorem RelativeVolumeComparison.antitone_ratio
    (h : RelativeVolumeComparison μ (modelVolume n (K^2))) (hn : 1 ≤ n) (x : Y) :
    AntitoneOn (volumeRatio n K μ x) (Ioi 0) := by
  intro r hr R hR hrR
  exact (div_le_div_iff₀ (modelVolume_pos hn (sq_nonneg K) hR)
    (modelVolume_pos hn (sq_nonneg K) hr)).mpr (h x hr hrR)

theorem ratio_to_euclidean {V : ℝ → ℝ} (hn : 1 ≤ n) (K : ℝ) {θ : ℝ}
    (h : Tendsto (fun r => V r / modelVolume n (K^2) r) (𝓝[>] 0) (𝓝 θ)) :
    Tendsto (fun r => V r / (euclideanUnitBallVolume n * r^n)) (𝓝[>] 0) (𝓝 θ) := by
  have ht := h.mul (tendsto_modelVolume_div_euclidean hn (sq_nonneg K))
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact div_mul_div_cancel₀ (modelVolume_pos hn (sq_nonneg K) hr).ne'

theorem RelativeVolumeComparison.density [ProperSpace Y] [BorelSpace Y]
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (h : RelativeVolumeComparison μ (modelVolume n (K^2))) (hn : 1 ≤ n)
    (x : Y) (hb : ∀ r : ℝ, 0 < r → μ.real (ball x r) ≤ modelVolume n (K^2) r) :
    ∃ θ : ℝ, θ ∈ Ioc (0:ℝ) 1 ∧
      (∀ r : ℝ, 0 < r → volumeRatio n K μ x r ≤ θ) ∧
      Tendsto (volumeRatio n K μ x) (𝓝[>] 0) (𝓝 θ) ∧
      Tendsto (fun r => μ.real (ball x r) / (euclideanUnitBallVolume n * r^n))
        (𝓝[>] 0) (𝓝 θ) := by
  have h₁ : ∀ r : ℝ, 0 < r → volumeRatio n K μ x r ≤ 1 := fun r hr =>
    (div_le_one (modelVolume_pos hn (sq_nonneg K) hr)).mpr (hb _ hr)
  have hbd : BddAbove (volumeRatio n K μ x '' Ioi 0) :=
    ⟨1,by rintro _ ⟨r,hr,rfl⟩; exact h₁ r hr⟩
  let θ := sSup (volumeRatio n K μ x '' Ioi 0)
  have ht : Tendsto (volumeRatio n K μ x) (𝓝[>] 0) (𝓝 θ) :=
    (h.antitone_ratio hn x).tendsto_nhdsGT hbd
  have hle (r : ℝ) (hr : 0 < r) : volumeRatio n K μ x r ≤ θ :=
    le_csSup hbd ⟨r,hr,rfl⟩
  have hpos : 0 < volumeRatio n K μ x 1 :=
    div_pos (ENNReal.toReal_pos (isOpen_ball.measure_ne_zero μ (nonempty_ball.mpr zero_lt_one))
      measure_ball_lt_top.ne) (modelVolume_pos hn (sq_nonneg K) zero_lt_one)
  refine ⟨θ,⟨hpos.trans_le (hle 1 zero_lt_one),?_⟩,hle,ht,
    ratio_to_euclidean (V := fun r => μ.real (ball x r)) hn K ht⟩
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with r hr using h₁ r hr

/-- An antitone volume ratio on the original scale is trapped between
its values at the squared scale and at the square root of the scale. -/
theorem ratios_between_scales {ρ : ℕ → ℝ} (hr : ∀ i, 0 < ρ i) (ht : Tendsto ρ atTop (𝓝 0))
    {a : ℕ → ℝ → ℝ} (ha : ∀ i, AntitoneOn (a i) (Ioi 0)) {θ : ℝ}
    (h₁ : Tendsto (fun i => a i (ρ i ^ 2)) atTop (𝓝 θ))
    (h₂ : Tendsto (fun i => a i (Real.sqrt (ρ i))) atTop (𝓝 θ))
    {R : ℝ} (hR : 0 < R) :
    Tendsto (fun i => a i (R*ρ i)) atTop (𝓝 θ) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₂ h₁ ?_ ?_
  · filter_upwards [ht.eventually (gt_mem_nhds (show 0 < 1/R^2 by positivity))] with i hi
    have hi' := hr i
    have hle : R*ρ i ≤ Real.sqrt (ρ i) := by
      rw [Real.le_sqrt (by positivity) hi'.le,mul_pow,pow_two (ρ i),← mul_assoc]
      exact mul_le_of_le_one_left hi'.le (by simpa [mul_comm] using
        ((lt_div_iff₀ (by positivity : 0 < R^2)).mp hi).le)
    exact ha i (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity)) hle
  · filter_upwards [ht.eventually (gt_mem_nhds hR)] with i hi
    have hi' := hr i
    apply ha i (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity))
    rw [sq]
    exact mul_le_mul_of_nonneg_right hi.le hi'.le

/-- A single eventual requirement on each inner sequence ensures
convergence of the volume ratios at every fixed multiple of the scale. -/
theorem diagonal_ratios {ρ : ℕ → ℝ} (hr : ∀ i, 0 < ρ i) (ht : Tendsto ρ atTop (𝓝 0))
    {a : ℕ → ℝ → ℝ} (ha : ∀ j, AntitoneOn (a j) (Ioi 0))
    {b : ℝ → ℝ} (hb : ∀ s, 0 < s → Tendsto (fun j => a j s) atTop (𝓝 (b s)))
    {θ : ℝ} (hd : Tendsto b (𝓝[>] 0) (𝓝 θ)) :
    ∃ P : ℕ → ℕ → Prop, (∀ i, ∀ᶠ j in atTop, P i j) ∧
      ∀ u : ℕ → ℕ, (∀ i, P i (u i)) → ∀ R : ℝ, 0 < R →
      Tendsto (fun i => a (u i) (R*ρ i)) atTop (𝓝 θ) := by
  let P (i j : ℕ) (s : ℝ) := dist (a j s) (b s) < ρ i
  have he (i : ℕ) (s : ℝ) (hs : 0 < s) : ∀ᶠ j in atTop, P i j s :=
    (hb s hs).eventually (ball_mem_nhds _ (hr i))
  refine ⟨fun i j => P i j (ρ i ^ 2) ∧ P i j (Real.sqrt (ρ i)),
    fun i => (he _ _ (pow_pos (hr i) _)).and (he _ _ (Real.sqrt_pos.mpr (hr i))),?_⟩
  intro u hu R hR
  have hel {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (hs' : Tendsto s atTop (𝓝 0))
      (hs'' : ∀ i, P i (u i) (s i)) : Tendsto (fun i => a (u i) (s i)) atTop (𝓝 θ) := by
    have hbs := hd.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs'
      (Eventually.of_forall hs))
    rw [Metric.tendsto_nhds] at hbs ⊢
    intro ε hε
    filter_upwards [hbs _ (half_pos hε),ht.eventually (gt_mem_nhds (half_pos hε))] with i hi hi'
    exact (dist_triangle _ (b (s i)) _).trans_lt
      ((add_lt_add ((hs'' i).trans hi') hi).trans_eq (add_halves ε))
  apply ratios_between_scales hr ht (fun i => ha (u i)) _ _ hR
  · exact hel (fun i => pow_pos (hr i) 2) (by simpa using ht.pow 2) (fun i => (hu i).1)
  · exact hel (fun i => Real.sqrt_pos.mpr (hr i)) (by simpa using ht.sqrt) (fun i => (hu i).2)

theorem ratio_blowup_volume {ρ : ℕ → ℝ} (hr : ∀ i, 0 < ρ i) (ht : Tendsto ρ atTop (𝓝 0))
    {a : ℕ → ℝ → ℝ} (hn : 1 ≤ n) {θ R : ℝ} (hR : 0 < R)
    (h : Tendsto (fun i => a i (R*ρ i) / modelVolume n (K^2) (R*ρ i)) atTop (𝓝 θ)) :
    Tendsto (fun i => a i (R*ρ i) / (ρ i)^n) atTop (𝓝 (θ*(euclideanUnitBallVolume n * R^n))) := by
  have hs : Tendsto (fun i => R*ρ i) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ht.const_mul R) (Eventually.of_forall fun i => mul_pos hR (hr i))
  have hmodel := (tendsto_modelVolume_div_euclidean hn (sq_nonneg K)).comp hs
  have h' := (h.mul hmodel).mul_const (euclideanUnitBallVolume n * R^n)
  rw [mul_one] at h'
  refine h'.congr' (Eventually.of_forall fun i => ?_)
  have hi := hr i
  have hV := euclideanUnitBallVolume_pos n
  simp only [Function.comp_apply,div_mul_div_cancel₀ (modelVolume_pos hn (sq_nonneg K)
    (mul_pos hR hi)).ne',mul_pow]
  field_simp

end CheegerColding
