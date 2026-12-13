import PDEWeak.DoComparison

/-!
# Differential tests at a parabolic two-point maximum

Moving the first point toward the second makes the distance term affine
near the contact. At a terminal time the left derivative alone suffices.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

open Filter Set InnerProductSpace
open scoped Topology ContDiff
open PshLines.FirstPass (ComplexModel)

namespace PDEWeak

/-- The directional derivative at a spatial contact controls the linear
distance penalty, including when the two points coincide. -/
theorem do_space_contact {n : ℕ} {u : ComplexModel n → ℝ} {x y : ComplexModel n}
    {D K L : ℝ} (hu : ContDiffAt ℝ 2 u x)
    (he : u y - u x = D * (K - ‖x‖^2 - (u x)^2))
    (hm : ∀ᶠ z in 𝓝 x, u y - u z ≤
      (D + L * (‖y-z‖ - ‖y-x‖)) * (K - ‖z‖^2 - (u z)^2)) :
    L * ‖y-x‖ * (K - ‖x‖^2 - (u x)^2) ≤
      (1 - 2*D*u x) * fderiv ℝ u x (y-x) - 2*D*inner ℝ x (y-x) := by
  let z (s : ℝ) := x + s • (y-x)
  have hz : HasDerivAt z (y-x) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (y-x)).const_add x
  have hz0 : z 0 = x := by simp [z]
  have hlim : Tendsto z (𝓝 0) (𝓝 x) := hz0 ▸ hz.continuousAt
  let F (s : ℝ) := u y - u (z s) -
    (D - s * (L * ‖y-x‖)) * (K - ‖z s‖^2 - (u (z s))^2)
  have hmax : IsLocalMax F 0 := by
    have h0 : F 0 = 0 := by simp only [F, hz0, zero_mul, sub_zero, he, sub_self]
    filter_upwards [hlim.eventually hm, gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)]
      with s hs hs1
    have hdir : y - z s = (1-s) • (y-x) := by
      rw [sub_smul, one_smul]
      exact (sub_add_eq_sub_sub _ _ _)
    have hD : D + L * (‖y-z s‖ - ‖y-x‖) = D - s * (L * ‖y-x‖) := by
      rw [hdir, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hs1)]
      ring
    rw [hD] at hs
    change F s ≤ F 0
    rw [h0]
    exact sub_nonpos.mpr hs
  have hcomp : HasDerivAt (fun s => u (z s)) (fderiv ℝ u x (y-x)) 0 :=
    (hu.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hz hz0.symm
  have hD := ((hasDerivAt_id' (0 : ℝ)).mul_const (L * ‖y-x‖)).const_sub D
  have hK := (hz.norm_sq.const_sub K).sub (hcomp.fun_pow 2)
  have hd := hmax.hasDerivAt_eq_zero ((hcomp.const_sub (u y)).sub (hD.mul hK))
  simp only [hz0, zero_mul, sub_zero, one_mul, Nat.cast_ofNat, Nat.reduceSub,
    pow_one] at hd
  linarith only [hd]

private theorem left_contact_nonneg {F : ℝ → ℝ} {t d : ℝ}
    (hd : HasDerivAt F d t) (he : F t = 0) (hm : ∀ᶠ s in 𝓝[<] t, F s ≤ 0) :
    0 ≤ d := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [self_mem_nhdsWithin, hm] with s hs hs'
  rw [slope_def_field, he, sub_zero]
  exact div_nonneg_of_nonpos hs' (sub_nonpos.mpr (show s < t from hs).le)

/-- The temporal contact inequality for the time weight of degree n. -/
theorem do_time_contact {n : ℕ} {f g : ℝ → ℝ} {a t D K p q : ℝ}
    (hat : a < t) (hf : HasDerivAt f p t) (hg : HasDerivAt g q t)
    (he : g t - f t = D * (K - (f t)^2))
    (hm : ∀ᶠ s in 𝓝[<] t, (s-a)^n * (g s-f s) ≤ ((t-a)^n * D) * (K - (f s)^2)) :
    D * (-(2 * f t * p) - (n:ℝ) * (K - (f t)^2) / (t-a)) ≤ q-p := by
  have hpos := sub_pos.mpr hat
  have hw : HasDerivAt (fun s => (s-a)^n) ((t-a)^n * ((n:ℝ)/(t-a))) t := by
    have hpow : (t-a)^n * ((n:ℝ)/(t-a)) = (n:ℝ) * (t-a)^(n-1) * 1 := by
      cases n with
      | zero => simp
      | succ k =>
        rw [pow_succ, Nat.succ_sub_one]
        field_simp
    rw [hpow]
    exact ((hasDerivAt_id' t).sub_const a).fun_pow n
  have hd := (hw.mul (hg.sub hf)).sub
    (((hf.fun_pow 2).const_sub K).const_mul ((t-a)^n * D))
  have h := left_contact_nonneg hd
    (by simp only [Pi.sub_apply, Pi.mul_apply, he, mul_assoc, sub_self])
    (hm.mono fun _ hs => sub_nonpos.mpr hs)
  simp only [Pi.sub_apply, he, Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
  apply le_of_mul_le_mul_left _ (pow_pos hpos n)
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

end PDEWeak
