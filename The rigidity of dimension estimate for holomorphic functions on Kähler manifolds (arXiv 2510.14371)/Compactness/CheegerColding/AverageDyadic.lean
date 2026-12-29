import CheegerColding.DyadicDrop
import CheegerColding.NearSegment

/-!
# Averaging the sum of errors on shrinking balls

At scale s the near-diagonal segment inequality gives a factor s^n
from the volume of a moving ball. The flux estimate uses s^(1-n),
leaving a summable factor s, also on a collapsed source.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {m : ℕ} {k R s : ℝ} {E : X → ℝ}

def tripleBallConstant (n : ℕ) : ℝ :=
  euclideanUnitBallVolume n * Real.exp ((n-1:ℕ)*(Real.sqrt ((1:ℝ)^2)*3)) * 3^n

def scaleConstant (n : ℕ) : ℝ≥0∞ :=
  2 * segmentConstant n 1 1 * ENNReal.ofReal (tripleBallConstant n)

theorem scaleConstant_ne_top (n : ℕ) : scaleConstant n ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (segmentConstant_ne_top _ _ _))
    ENNReal.ofReal_ne_top

theorem RicciModel.triple_ball (M : RicciModel m k X) (hk : k ≤ 1)
    (hs : 0 < s) (hs₁ : s ≤ 1) (p : X) :
    M.volume (ball p (3*s)) ≤ ENNReal.ofReal (tripleBallConstant (m+1)) * ENNReal.ofReal (s^(m+1)) := by
  let _ := M.proper
  have hp := euclideanUnitBallVolume_pos (m+1)
  have h : M.volume.real (ball p (3*s)) ≤ tripleBallConstant (m+1) * s^(m+1) := by
    apply (M.volume_le_model hk _ (by positivity)).trans
    apply (model_ball_bound (by omega) 1 (by positivity) (by linarith : 3*s ≤ 3)).trans_eq
    rw [tripleBallConstant,mul_pow]
    ring
  have hh := ENNReal.ofReal_le_ofReal h
  rwa [Measure.real,ENNReal.ofReal_toReal measure_ball_lt_top.ne,
    ENNReal.ofReal_mul (by unfold tripleBallConstant; positivity)] at hh

theorem RicciModel.average_scale (M : RicciModel m k X) (hk : k ≤ 1)
    (o : X) (hs : 0 < s) (hs₁ : s ≤ 1) (he : Continuous E) :
    (∫⁻ p in ball o 1, scaleCost (m+1) M.volume E s p ∂M.volume) ≤
      ENNReal.ofReal s * (scaleConstant (m+1) *
        ∫⁻ x in ball o 5, ENNReal.ofReal (E x) ∂M.volume) := by
  let _ := M.proper
  let f := fun z => ENNReal.ofReal (E z)
  have hf : Continuous f := ENNReal.continuous_ofReal.comp he
  have hm : Measurable (Function.uncurry (timeCost f)) :=
    (measurable_segmentMinimum hf).lintegral_prod_right'
  have hh := M.near_segments hk o hs hs₁ hf (M.triple_ball hk hs hs₁)
  let J := ∫⁻ x in ball o 5, f x ∂M.volume
  unfold scaleCost
  rw [lintegral_const_mul _ (measurable_lintegral_ball M.volume s hm)]
  apply (mul_le_mul_right hh _).trans_eq
  have hcan : ENNReal.ofReal (s / s^(m+1)) * ENNReal.ofReal (s^(m+1)) = ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_mul (by positivity),div_mul_cancel₀ _ (by positivity)]
  calc
    _ = (ENNReal.ofReal (s / s^(m+1)) * ENNReal.ofReal (s^(m+1))) *
        (scaleConstant (m+1) * J) := by unfold J scaleConstant; ac_rfl
    _ = _ := by rw [hcan]

theorem RicciModel.average_dyadic (M : RicciModel m k X) (hk : k ≤ 1) (o : X)
    (hR : 0 < R) (hR₁ : R ≤ 1) (he : Continuous E) :
    (∫⁻ p in ball o 1, dyadicCost (m+1) M.volume E R p ∂M.volume) ≤
      2 * scaleConstant (m+1) * ∫⁻ x in ball o 5, ENNReal.ofReal (E x) ∂M.volume := by
  let _ := M.proper
  let J := ∫⁻ x in ball o 5, ENNReal.ofReal (E x) ∂M.volume
  unfold dyadicCost
  rw [lintegral_tsum (fun j => (measurable_scaleCost (m+1) M.volume he
    (dyadicRadius R j)).aemeasurable)]
  calc
    _ ≤ ∑' j : ℕ, (2⁻¹ : ℝ≥0∞)^j * (scaleConstant (m+1) * J) := by
      apply ENNReal.tsum_le_tsum
      intro j
      apply (M.average_scale hk o (dyadicRadius_pos hR j)
        ((dyadicRadius_le hR.le j).trans hR₁) he).trans
      apply mul_le_mul_left
      apply le_trans (ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_left (by positivity : 0 ≤ (1/2:ℝ)^j) hR₁))
      rw [ENNReal.ofReal_pow (by norm_num)]
      norm_num [ENNReal.ofReal_div_of_pos]
    _ = _ := by rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two,mul_assoc]

end CheegerColding
