import InteriorCMA.VectorGreen
import InteriorCMA.Sphere

/-!
# Averaging the ellipsoid comparison

At a fixed radius, average the comparison for all the translates of a
potential used by the Green kernel. The spherical measure is taken in
the coordinates of the comparison, independently of the Green shifts.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Metric Set InteriorCMA InteriorCMA.Regularity
noncomputable section
namespace PDEWeak

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {u g : E → ℝ} {z : E} {t : ℝ}

private theorem green_constant (z : E) (ht : 0 < t) (c : ℝ) :
    G (fun _ => c) t z = c := by
  have hm (s : ℝ) : ballMean (fun _ => c) s z = c :=
    setAverage_const (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
      measure_closedBall_lt_top.ne c
  rw [G_real continuous_const ht.le]
  exact le_antisymm
    (green_upper ht (radial_integrable continuous_const z t) (fun s _ => (hm s).le))
    (green_lower ht (radial_integrable continuous_const z t) (fun s _ => (hm s).ge))

private theorem shift_integrable (hu : Continuous u) (t : ℝ) (z : E) :
    IntegrableOn (fun w : ℝ × E => w.1 * u (z + w.1 • w.2)) (region E t) volume := by
  simpa only [smul_eq_mul] using int_shift hu t z

private theorem green_affine_combination (hu : Continuous u) (hg : Continuous g)
    (z : E) (ht : 0 < t) (ε b : ℝ) :
    G (fun x => u x + (g x - ε) * b) t z =
      green u t z + (green g t z - ε) * b := by
  have hε := green_constant z ht ε
  rw [← G_real hu ht.le, ← G_real hg ht.le]
  conv_rhs => rw [← hε]
  have hi := shift_integrable (u := fun x => g x - ε) (by fun_prop) t z
  simp only [G, smul_eq_mul, mul_add, ← mul_assoc]
  rw [integral_add (shift_integrable hu t z) (hi.mul_const b), integral_mul_const]
  simp_rw [mul_sub]
  rw [integral_sub (shift_integrable hg t z) (shift_integrable (continuous_const (y := ε)) t z)]
  ring

/-- A comparison on the closed Green ball passes to the same comparison
for the Green averages, with the same error and in the same coordinates. -/
theorem green_sphere_comparison [Nontrivial E] (hu : Continuous u) (hg : Continuous g)
    (A : E ≃L[ℝ] E) {r ε : ℝ} (ht : 0 < t)
    (h : ∀ p ∈ closedBall z t,
      u p + (g p - ε) * r^2 ≤ sphereMean (fun y => u (p + A y)) r 0) :
    green u t z + (green g t z - ε) * r^2 ≤
      sphereMean (fun y => green u t (z + A y)) r 0 := by
  let μ := (volume : Measure E).toSphere
  let F (w : ℝ × E) (y : sphere (0:E) 1) :=
    (w.1 * u (z + A (0 + r • (y:E)) + w.1 • w.2) +
     w.1 * u (z + A (0 - r • (y:E)) + w.1 • w.2)) / 2
  have hF : Continuous F.uncurry := by unfold F Function.uncurry; fun_prop
  have hi : Integrable F.uncurry ((volume.restrict (region E t)).prod μ) := by
    have h' := hF.continuousOn.integrableOn_compact
      (μ := volume.prod μ) ((compact_region E t).prod isCompact_univ)
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h'
  have hpos : 0 ≤ factor E t := by unfold factor; positivity
  rw [← green_affine_combination hu hg z ht]
  calc
    _ ≤ factor E t * ∫ w in region E t, (μ.real univ)⁻¹ * ∫ y, F w y ∂μ := by
      apply mul_le_mul_of_nonneg_left _ hpos
      refine setIntegral_mono_on
        (int_shift (u := fun x => u x + (g x - ε) * r^2) (by fun_prop) t z)
        (hi.integral_prod_left.const_mul _) (compact_region E t).measurableSet ?_
      intro w hw
      have hw0 : 0 ≤ w.1 := hw.1.1
      have hwz : z + w.1 • w.2 ∈ closedBall z t := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hw0]
        exact (mul_le_of_le_one_right hw0 (by simpa using hw.2 : ‖w.2‖ ≤ 1)).trans hw.1.2
      refine (mul_le_mul_of_nonneg_left (h _ hwz) hw0).trans_eq ?_
      delta sphereMean
      rw [average_eq, smul_eq_mul, mul_left_comm, ← integral_const_mul]
      congr 1
      apply integral_congr_ae
      filter_upwards with y
      unfold F
      rw [add_right_comm z (w.1 • w.2), add_right_comm z (w.1 • w.2)]
      ring
    _ = _ := by
      delta sphereMean
      rw [integral_const_mul, integral_integral_swap hi, mul_left_comm, ← integral_const_mul,
        average_eq, smul_eq_mul, ← G_real hu ht.le]
      congr 1
      apply integral_congr_ae
      filter_upwards with y
      unfold F G
      rw [integral_div, integral_add (shift_integrable hu t _) (shift_integrable hu t _)]
      simp only [smul_eq_mul]
      ring

end PDEWeak
