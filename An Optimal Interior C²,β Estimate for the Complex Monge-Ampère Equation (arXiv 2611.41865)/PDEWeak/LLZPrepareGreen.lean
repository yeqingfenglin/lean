import PDEWeak.GreenDeterminant
import PDEWeak.FrozenMatrix

/-!
# Local bounds for repeated Green regularization

The second averaging step only uses the first two derivatives on the
averaging balls. For Lipschitz control of the Hessian, project onto a
norming functional and truncate the scalar function outside this range.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
open Metric Set MeasureTheory InteriorCMA InteriorCMA.Regularity
open scoped ComplexOrder
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
noncomputable section
namespace PDEWeak.LLZPrepare

section Local

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u v : E → ℝ} {w : E → F} {x y : E} {t b B : ℝ}

theorem lower (hu : Continuous u) (ht : 0 < t)
    (h : ∀ z ∈ closedBall x t, b ≤ u z) : b ≤ green u t x := by
  apply green_lower ht (radial_integrable hu x t)
  intro s hs
  have hi : IntegrableOn (fun z => u (x+s • z)) (closedBall (0:E) 1) volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
  obtain ⟨z,hz,hav⟩ := exists_le_setAverage
    (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne hi
  exact (h _ (shifted_mem hs hz)).trans hav

theorem upper (hu : Continuous u) (ht : 0 < t)
    (h : ∀ z ∈ closedBall x t, u z ≤ b) : green u t x ≤ b := by
  apply green_upper ht (radial_integrable hu x t)
  intro s hs
  have hi : IntegrableOn (fun z => u (x+s • z)) (closedBall (0:E) 1) volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
  obtain ⟨z,hz,hav⟩ := exists_setAverage_le
    (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne hi
  exact hav.trans (h _ (shifted_mem hs hz))

theorem green_eq (ht : 0 < t) (he : EqOn u v (closedBall x t)) :
    green u t x = green v t x := by
  unfold green
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.le] at hs
  dsimp only [ballMean]
  rw [setAverage_eq, setAverage_eq]
  congr 2
  apply setIntegral_congr_fun measurableSet_closedBall
  intro z hz
  apply he
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
  exact (mul_le_of_le_one_right hs.1 (mem_closedBall_zero_iff.mp hz)).trans hs.2

theorem G_norm (hw : Continuous w) (ht : 0 < t)
    (hb : ∀ z ∈ closedBall x t, ‖w z‖ ≤ B) : ‖G w t x‖ ≤ B := by
  obtain ⟨L,hL,h⟩ := exists_dual_vector'' ℝ (G w t x)
  change L (G w t x) = ‖G w t x‖ at h
  rw [← h, G_proj hw ht.le]
  apply upper (L.continuous.comp hw) ht
  intro z hz
  exact (le_abs_self _).trans ((L.le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (hb _ hz)))

theorem G_lipschitz (hw : Continuous w) (ht : 0 < t) (hB : 0 ≤ B)
    (hx : ∀ z ∈ closedBall x t, ‖w z‖ ≤ B)
    (hy : ∀ z ∈ closedBall y t, ‖w z‖ ≤ B) :
    ‖G w t y - G w t x‖ ≤ (4*((Module.finrank ℝ E:ℝ)+1)/t) * B * dist y x := by
  obtain ⟨L,hL,h⟩ := exists_dual_vector'' ℝ (G w t y - G w t x)
  change L (G w t y - G w t x) = ‖G w t y - G w t x‖ at h
  let g (z : E) := max (-B) (min B (L (w z)))
  have hc : Continuous g := by unfold g; fun_prop
  have hb (z : E) : |g z| ≤ B := abs_le.mpr
    ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have he (p : E) (hp : ∀ z ∈ closedBall p t, ‖w z‖ ≤ B) :
      green (fun z => L (w z)) t p = green g t p := by
    apply green_eq ht
    intro z hz
    have h' : |L (w z)| ≤ B := (L.le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (hp _ hz))
    obtain ⟨hl,hu⟩ := abs_le.mp h'
    simp only [g,min_eq_right hu,max_eq_right hl]
  rw [← h, map_sub, G_proj hw ht.le, G_proj hw ht.le, he y hy, he x hx,dist_eq_norm]
  exact (le_abs_self _).trans (green_lip hc hB hb ht x y)

theorem green_gradient (hu : ContDiff ℝ 1 u) (ht : 0 < t) :
    fderiv ℝ (green u t) = G (fderiv ℝ u) t := by
  rw [← G_real hu.continuous ht.le]
  exact funext fun z => (G_deriv (hu.differentiable one_ne_zero)
    (hu.continuous_fderiv one_ne_zero) t z).fderiv

theorem green_hessian (hu : ContDiff ℝ 2 u) (ht : 0 < t) :
    fderiv ℝ (fderiv ℝ (green u t)) = G (fderiv ℝ (fderiv ℝ u)) t := by
  rw [green_gradient (hu.of_le (by norm_num)) ht]
  obtain ⟨hd,hc⟩ := contDiff_one_iff_fderiv.mp (hu.fderiv_right (m := 1) (by norm_num))
  exact funext fun z => (G_deriv hd hc t z).fderiv

end Local

variable {n : ℕ} {u : ComplexModel n → ℝ} {x : ComplexModel n} {t b : ℝ}
local notation "X" => ComplexModel n

/-- A constant determinant floor survives another Green average. -/
theorem green_floor (hn : 0 < n) (hu : ContDiff ℝ 2 u) (ht : 0 < t) (hb : 0 ≤ b)
    (hp : ∀ z ∈ closedBall x t, (complexHessian u z).PosSemidef)
    (hd : ∀ z ∈ closedBall x t, b^n ≤ (complexHessian u z).det.re) :
    (complexHessian (green u t) x).PosSemidef ∧
      b^n ≤ (complexHessian (green u t) x).det.re := by
  have hc := green_two (hu.of_le (by norm_num)) ht
  apply (mixed_iff_det hn (complexHessian_isHermitian hc.contDiffAt) hb).mp
  intro M hM hdet
  change _ ≤ (M * averageHessian u t x).trace.re
  rw [mixed_commutes M hu ht]
  have hf := (testTrace M).continuous.comp
    ((hu.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero)
  simp only [Function.comp_def,testTrace_eq] at hf
  exact lower hf ht (fun z hz => det_to_mixed hn (hp _ hz) hb (hd _ hz) hM hdet)

end PDEWeak.LLZPrepare
