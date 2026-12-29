import CheegerColding.SegmentPoincare
import CheegerColding.VolumeGrowth
import CheegerColding.HarmonicDefect

/-!
# The cost of separated values on a pair of balls

Testing Poincaré on small balls about both endpoints yields a bound
for the volume of a fourfold enlargement. The radius drops out before
the covering argument, so no lower bound on volumes is required.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate
open scoped ENNReal

variable {α β d : ℝ}

private theorem pair_cost {a b v w s t : ℝ≥0∞} (ha : 0 < α) (hd : 0 < d)
    (hv : v ≠ 0) (hv' : v ≠ ⊤) (hx : v ≤ w * a) (hy : v ≤ w * b)
    (h : (ENNReal.ofReal (α*d))^2 * b * a ≤
      (ENNReal.ofReal (4*d))^2 * (v * s * t)) :
    v ≤ w^2 * s * ENNReal.ofReal (4/α)^2 * t := by
  have hp : 0 < ENNReal.ofReal (α*d)^2 * v := by
    have := pos_of_ne_zero hv
    positivity
  have hf : ENNReal.ofReal (α*d)^2 * v ≠ ⊤ := by finiteness
  apply (ENNReal.mul_le_mul_iff_right hp.ne' hf).mp
  have he : ENNReal.ofReal (4*d) = ENNReal.ofReal (α*d) * ENNReal.ofReal (4/α) := by
    rw [← ENNReal.ofReal_mul (by positivity),show α*d*(4/α) = 4*d by field_simp]
  calc
    _ ≤ ENNReal.ofReal (α*d)^2 * (w*b) * (w*a) :=
      mul_le_mul' (mul_le_mul_right hy _) hx
    _ = w^2 * (ENNReal.ofReal (α*d)^2 * b * a) := by ring
    _ ≤ w^2 * (ENNReal.ofReal (4*d)^2 * (v * s * t)) := mul_le_mul_right h _
    _ = _ := by rw [he]; ring

def slopeCost (n : ℕ) (α β : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (growthConstant n 1 25 β)^2 * segmentConstant n 1 1 *
    ENNReal.ofReal (4/α)^2

theorem slopeCost_ne_top (n : ℕ) (α β : ℝ) : slopeCost n α β ≠ ⊤ := by
  have := segmentConstant_ne_top n 1 1
  unfold slopeCost
  finiteness

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}
  {k : ℝ} {x y : X}

theorem cost_of_separated (D : LeviCivitaData g) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hRic : ∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v)
    {f : X → ℝ} (hf : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ f)
    (ha : 0 < α) (hb : 0 < β) (hb' : β ≤ 1) (hd₀ : 0 < d) (hd₁ : d < 1/16)
    (he : dist x y = d)
    (h : ∀ z ∈ ball x (β*d), ∀ u ∈ ball y (β*d), α*d ≤ |f z - f u|) :
    g.volumeMeasure (ball x (4*(6*d))) ≤
      slopeCost (m+1) α β * ∫⁻ z in ball x (6*d), ENNReal.ofReal (energy D f z) ∂g.volumeMeasure := by
  let _ := proper_of_complete hc hd
  let μ := g.volumeMeasure
  let _ : μ.IsOpenPosMeasure := g.volumeMeasure_isOpenPosMeasure
  let V := ball x (4*(6*d))
  let A := ball x (β*d)
  let B := ball y (β*d)
  let U := ball x (2*d)
  have hr : β*d ≤ d := mul_le_of_le_one_left hd₀.le hb'
  have hA : A ⊆ U := ball_subset_ball (by linarith)
  have hB : B ⊆ U := ball_subset_ball' (by linarith [dist_comm x y])
  have hU : U ⊆ V := ball_subset_ball (by linarith)
  have hv (p : X) (hp : dist x p ≤ d) :
      μ V ≤ ENNReal.ofReal (growthConstant (m+1) 1 25 β) * μ (ball p (β*d)) := by
    have hs : V ⊆ ball p (25*d) := ball_subset_ball' (by linarith [dist_comm x p])
    apply ((measure_mono hs).trans (volume_growth D (by omega) hc hd hk
      (by positivity : 0 < β*d) (by linarith : β*d ≤ 25*d) (by
        intro z _
        simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,neg_mul] using hRic z))).trans
    unfold growthConstant
    rw [mul_div_mul_right _ _ hd₀.ne']
    have hkd : k * (25*d) ≤ 1 * 25 := mul_le_mul hk' (by linarith) (by positivity) zero_le_one
    gcongr
  have hv₀ : 0 < μ V := isOpen_ball.measure_pos μ (nonempty_ball.mpr (by positivity))
  apply pair_cost ha hd₀ hv₀.ne' measure_ball_lt_top.ne
    (hv x (by simpa using hd₀.le)) (hv y he.le)
  have hl : ENNReal.ofReal (α*d)^2 * μ B * μ A ≤
      ∫⁻ z in U, ∫⁻ u in U, ENNReal.ofReal |f z - f u|^2 ∂μ ∂μ := by
    rw [← setLIntegral_const,← setLIntegral_const]
    apply le_trans _ (lintegral_mono_set hA)
    apply setLIntegral_mono' measurableSet_ball
    intro z hz
    apply le_trans _ (lintegral_mono_set hB)
    exact setLIntegral_mono' measurableSet_ball fun u hu =>
      pow_le_pow_left' (ENNReal.ofReal_le_ofReal (h z hz u hu)) _
  have ht := poincare_pair_sq D (by omega) hc hd hk (o := x) (by positivity : 0 < 2*d)
    (by intro z _; simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,neg_mul] using hRic z) hf
  rw [show 2*(2*d) = 4*d by ring,show 3*(2*d) = 6*d by ring] at ht
  refine (hl.trans ht).trans (mul_le_mul_right (mul_le_mul' (mul_le_mul' (measure_mono hU) ?_) ?_) _)
  · have : 2*d ≤ 1 := by linarith
    unfold segmentConstant
    gcongr
  · apply lintegral_mono
    intro z
    change ENNReal.ofReal (g.tangentNorm z (D.gradient f z))^2 ≤ ENNReal.ofReal (energy D f z)
    rw [← gradNorm_sq,ENNReal.ofReal_pow (show 0 ≤ g.tangentNorm z (D.gradient f z) from Real.sqrt_nonneg _)]

end CheegerColding
