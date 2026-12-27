import InteriorCMA.VectorGreen

/-!
# Derivative stability of Green averages under uniform approximation

The factor s in the radial integral exactly absorbs the cost of translating
the sphere of radius s. Projection by a norming functional gives the
Banach-valued bound from the scalar estimate.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
open Metric Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace InteriorCMA.Regularity
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u : E → ℝ} {v : E → F} {t s B : ℝ}

theorem ball_lip (hu : Continuous u) (hB : 0 ≤ B) (hb : ∀ x, |u x| ≤ B)
    (hs : 0 < s) (x y : E) :
    |s*ballMean u s y - s*ballMean u s x| ≤ 2*B*((Module.finrank ℝ E:ℝ)+1)*‖y-x‖ := by
  let a := s⁻¹ • (y-x)
  let w (z : E) := u (x+s • z)
  have h := average_translate (w := w) (v := a) (by unfold w; fun_prop)
    hB (fun _ _ => hb _)
  have he (z : E) : w (a+z) = u (y+s • z) := by
    unfold w a
    rw [smul_add,← add_assoc,smul_inv_smul₀ hs.ne',add_sub_cancel]
  simp_rw [he] at h
  rw [← mul_sub, abs_mul, abs_of_pos hs]
  apply (mul_le_mul_of_nonneg_left h hs.le).trans
  rw [mul_left_comm s, ← Real.norm_of_nonneg hs.le, ← norm_smul]
  unfold a
  rw [smul_inv_smul₀ hs.ne']

theorem green_lip (hu : Continuous u) (hB : 0 ≤ B) (hb : ∀ x, |u x| ≤ B)
    (ht : 0 < t) (x y : E) :
    |green u t y - green u t x| ≤ (4*((Module.finrank ℝ E:ℝ)+1)/t) * B * ‖y-x‖ := by
  let A := 2*B*((Module.finrank ℝ E:ℝ)+1)*‖y-x‖
  let f (s : ℝ) := s*ballMean u s y - s*ballMean u s x
  have hy := radial_integrable hu y t
  have hx := radial_integrable hu x t
  have hi : IntervalIntegrable f volume 0 t := hy.sub hx
  have h1 : |∫ s in (0:ℝ)..t, f s| ≤ t*A := by
    apply (intervalIntegral.abs_integral_le_integral_abs ht.le).trans
    have hA : IntervalIntegrable (fun _ => A) volume 0 t :=
      continuous_const.intervalIntegrable _ _
    have h := intervalIntegral.integral_mono_on_of_le_Ioo ht.le hi.abs hA
      (fun _ hs => ball_lip hu hB hb hs.1 x y)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using h
  unfold green
  rw [← mul_sub,← intervalIntegral.integral_sub hy hx,abs_mul,abs_of_pos (by positivity : 0 < 2/t^2)]
  apply (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2/t^2)).trans
  unfold A
  exact le_of_eq (by field_simp; ring)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
theorem projection_bound (hb : ∀ x, ‖v x‖ ≤ B) {L : F →L[ℝ] ℝ} (hL : ‖L‖ ≤ 1) (x : E) :
    |L (v x)| ≤ B := by
  rw [← Real.norm_eq_abs]
  exact (L.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (hb x))

theorem G_bound (hv : Continuous v) (hb : ∀ x, ‖v x‖ ≤ B)
    (ht : 0 < t) (x : E) : ‖G v t x‖ ≤ B := by
  obtain ⟨L,hL,h⟩ := exists_dual_vector'' ℝ (G v t x)
  change L (G v t x) = ‖G v t x‖ at h
  rw [← h, G_proj hv ht.le]
  apply green_upper ht (radial_integrable (L.continuous.comp hv) _ _)
  intro s _
  have hi : IntegrableOn (fun y => L (v (x+s • y))) (closedBall (0:E) 1) volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
  obtain ⟨y,_,hy⟩ := exists_setAverage_le
    (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne hi
  exact hy.trans ((le_abs_self _).trans (projection_bound hb hL _))

theorem G_deriv_bound (hv : Continuous v) (hB : 0 ≤ B) (hb : ∀ x, ‖v x‖ ≤ B)
    (ht : 0 < t) (x : E) : ‖fderiv ℝ (G v t) x‖ ≤ (4*((Module.finrank ℝ E:ℝ)+1)/t)*B := by
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  filter_upwards with y
  obtain ⟨L,hL,h⟩ := exists_dual_vector'' ℝ (G v t y - G v t x)
  change L (G v t y - G v t x) = ‖G v t y - G v t x‖ at h
  rw [← h,map_sub,G_proj hv ht.le,G_proj hv ht.le]
  exact (le_abs_self _).trans (green_lip (L.continuous.comp hv) hB (projection_bound hb hL) ht _ _)

end InteriorCMA.Regularity
