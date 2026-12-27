import InteriorCMA.PotentialLimit

/-!
# Mean oscillation and compact smoothing for the Poisson estimate

The difference of two translated kernels annihilates constants. Its
Lipschitz bound gives an oscillation gain proportional to the ratio of
the radii. This gain will absorb the larger ball oscillation.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology
open PshLines.FirstPass (ComplexModel)
open InteriorCMA.Poisson
noncomputable section
namespace PDEWeak.RoughPoisson
variable {n : ℕ} {o z x : ComplexModel n} {F V : ComplexModel n → ℝ} {s r A D : ℝ}
local notation "X" => ComplexModel n
local notation "d" => Module.finrank ℝ (ComplexModel n)

def oscillation (F : X → ℝ) (z : X) (r : ℝ) :=
  ⨍ x in ball z r, ‖F x - ⨍ y in ball z r, F y‖

theorem ball_int (h : LocallyIntegrable F volume) (z : X) (r : ℝ) :
    IntegrableOn F (ball z r) volume :=
  (h.integrableOn_isCompact (isCompact_closedBall z r)).mono_set ball_subset_closedBall

theorem vol_pos (z : X) (hr : 0 < r) : 0 < volume.real (ball z r) :=
  ENNReal.toReal_pos (measure_ball_pos volume z hr).ne' measure_ball_lt_top.ne

theorem oscillation_nonneg (F : X → ℝ) (z : X) (r : ℝ) : 0 ≤ oscillation F z r := by
  rw [oscillation,setAverage_eq,smul_eq_mul]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)

theorem oscillation_mul (F : X → ℝ) (z : X) (hr : 0 < r) :
    volume.real (ball z r) * oscillation F z r =
      ∫ x in ball z r, |F x - ⨍ y in ball z r, F y| := by
  simp only [oscillation,setAverage_eq,smul_eq_mul,Real.norm_eq_abs]
  rw [mul_inv_cancel_left₀ (vol_pos z hr).ne']

theorem oscillation_le (hF : LocallyIntegrable F volume) (z : X) (hr : 0 < r) (c : ℝ) :
    volume.real (ball z r) * oscillation F z r ≤ 2 * ∫ x in ball z r, |F x - c| := by
  have : IsFiniteMeasure (volume.restrict (ball z r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let m := ⨍ y in ball z r, F y
  have hi := ball_int hF z r
  have hcm : volume.real (ball z r) * |m - c| ≤ ∫ x in ball z r, |F x - c| := by
    have he : volume.real (ball z r) * (m-c) = ∫ x in ball z r, F x - c := by
      rw [integral_sub hi (integrable_const _),setIntegral_const,smul_eq_mul]
      unfold m
      rw [setAverage_eq,smul_eq_mul,mul_sub,mul_inv_cancel_left₀ (vol_pos z hr).ne']
    rw [← abs_of_pos (vol_pos z hr),← abs_mul,he]
    exact abs_integral_le_integral_abs
  rw [oscillation_mul _ _ hr]
  calc
    _ ≤ ∫ x in ball z r, |F x - c| + |m-c| := by
      apply integral_mono (hi.sub (integrable_const m)).abs
        ((hi.sub (integrable_const c)).abs.add (integrable_const _))
      intro y
      exact abs_sub_le _ _ _ |>.trans_eq (congrArg (|F y - c| + ·) (abs_sub_comm c m))
    _ ≤ _ := by
      have hh : Integrable (fun x => |F x - c|) (volume.restrict (ball z r)) :=
        (hi.sub (integrable_const c)).abs
      rw [integral_add hh (integrable_const _),
        setIntegral_const,smul_eq_mul]
      linarith

theorem approx_integrable (hF : LocallyIntegrable F volume) (hs : 0 < s) (x : X) :
    Integrable (fun y => F y * shrink (rho n) s (x-y)) volume :=
  ((rho_bump n).shrink_compact hs).convolutionExists_right
    (ContinuousLinearMap.lsmul ℝ ℝ) hF ((rho_bump n).shrink_smooth s).continuous x

theorem approx_sub (hF : LocallyIntegrable F volume) (hV : LocallyIntegrable V volume)
    (hs : 0 < s) (x : X) :
    approx n s (F-V) x = approx n s F x - approx n s V x := by
  simp only [approx,conv,smul_eq_mul,Pi.sub_apply,sub_mul]
  rw [integral_sub (approx_integrable hF hs x) (approx_integrable hV hs x),sub_div]

private theorem cut {k : X → ℝ} (hk : ∀ y ∉ ball z (2*s), k y = 0)
    {C : ℝ} (hC : ∀ y, |k y| ≤ C) (hF : LocallyIntegrable F volume) :
    |∫ y, F y * k y| ≤ C * ∫ y in ball z (2*s), |F y| := by
  have he : (∫ y in ball z (2*s), F y * k y) = ∫ y, F y * k y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hk y hy,mul_zero]
  rw [← he,← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((ball_int hF _ _).abs.const_mul C) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hC y) (abs_nonneg _)

theorem rho_out (hs : 0 < s) (hx : x ∈ ball z s) (y : X) (hy : y ∉ ball z (2*s)) :
    shrink (rho n) s (x-y) = 0 := by
  by_contra h
  have hz := (rho_bump n).shrink_support hs (subset_tsupport _ h)
  have hxy : dist y x < s := by
    simpa [mem_ball,dist_eq_norm,norm_sub_rev] using hz
  exact hy (mem_ball.mpr (by linarith [dist_triangle y x z,mem_ball.mp hx]))

theorem approx_le (hs : 0 < s) (hx : x ∈ ball z s) (hF : LocallyIntegrable F volume)
    (hA : ∀ y : X, ‖rho n y‖ ≤ A) :
    |approx n s F x| ≤ (A * ∫ y in ball z (2*s), |F y|) / s^d := by
  simp only [approx,conv,smul_eq_mul,abs_div,abs_of_pos (pow_pos hs _)]
  exact div_le_div_of_nonneg_right (cut (rho_out hs hx)
    (fun y => by simpa only [Real.norm_eq_abs,shrink] using hA (s⁻¹ • (x-y))) hF) (by positivity)

theorem approx_diff_le (hs : 0 < s) (hrs : r ≤ s) (hx : x ∈ ball z r)
    (hF : LocallyIntegrable F volume) (hD : 0 ≤ D) (hd : ∀ y : X, ‖fderiv ℝ (rho n) y‖ ≤ D) :
    |approx n s F x - approx n s F z| ≤
      (D * (r/s) * (volume.real (ball z (2*s)) * oscillation F z (2*s))) / s^d := by
  let k (y : X) := shrink (rho n) s (x-y) - shrink (rho n) s (z-y)
  have hk (y : X) (hy : y ∉ ball z (2*s)) : k y = 0 := by
    unfold k
    rw [rho_out hs (ball_subset_ball hrs hx) y hy,rho_out hs (mem_ball_self hs) y hy,sub_zero]
  have hk' (y : X) : |k y| ≤ D * (r/s) := by
    have h := (convex_univ : Convex ℝ (univ : Set X)).norm_image_sub_le_of_norm_fderiv_le
      (f := rho n) (fun y _ => (rho_smooth n).differentiable (by simp) y)
      (fun y _ => hd y) (mem_univ (s⁻¹ • (z-y))) (mem_univ (s⁻¹ • (x-y)))
    rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg
      (inv_nonneg.mpr hs.le),Real.norm_eq_abs] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hD)
    rw [← div_eq_inv_mul,← dist_eq_norm]
    exact div_le_div_of_nonneg_right (mem_ball.mp hx).le hs.le
  let M := ⨍ y in ball z (2*s), F y
  let G (y : X) := F y - M
  have hG : LocallyIntegrable G volume := hF.sub (continuous_const.locallyIntegrable)
  have hc (w : X) : approx n s (fun _ => M) w = M * ∫ y : X, rho n y := by
    rw [approx_repr n hs,integral_const_mul]
  have he (w : X) : approx n s G w = approx n s F w - M * ∫ y : X, rho n y :=
    (approx_sub hF ((continuous_const (y := M)).locallyIntegrable) hs w).trans
      (congrArg (approx n s F w - ·) (hc w))
  have he' : approx n s F x - approx n s F z = (∫ y, G y * k y) / s^d := by
    rw [← sub_sub_sub_cancel_right (approx n s F x) (approx n s F z)
      (M * ∫ y : X, rho n y),← he,← he]
    simp only [approx,conv,smul_eq_mul,k,mul_sub]
    rw [integral_sub (approx_integrable hG hs x) (approx_integrable hG hs z),sub_div]
  rw [he',abs_div,abs_of_pos (pow_pos hs _),oscillation_mul _ _ (by positivity)]
  exact div_le_div_of_nonneg_right (cut hk hk' hG) (by positivity)

end PDEWeak.RoughPoisson
