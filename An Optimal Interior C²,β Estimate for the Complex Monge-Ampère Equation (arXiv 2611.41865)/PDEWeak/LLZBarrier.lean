import PDEWeak.FrozenComparison
import InteriorCMA.Extremum
import InteriorCMA.Matrix

/-!
# Local freezing by a zero-boundary solve

The smooth potential and a reference potential agree on the unit sphere.
Outside the half ball their determinants are ordered. On the three-quarter
ball the reference is close to the given weak solution. A quadratic tilt
forces an interior maximum into the half ball, where comparison with the
weak solution moves the maximum back to the larger sphere.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
open Filter Metric Set TopologicalSpace InteriorCMA
open scoped ComplexOrder Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
noncomputable section

namespace PDEWeak.LLZ

variable {n : ℕ} {x : ComplexModel n} {u f w v : ComplexModel n → ℝ}
  {a b e : ℝ}
local notation "X" => ComplexModel n

/-- Strict determinant budget for an interior maximum. -/
theorem tilt_budget (hn : 0 < n) (ha : 0 < a)
    (hv : ContDiffAt ℝ 2 v x) (hp : (complexHessian v x).PosDef)
    (hw : ContDiffAt ℝ 2 w x)
    (hm : IsLocalMax (fun y => v y - w y + a * ‖y‖^2) x) :
    (complexHessian v x).det.re + a^n ≤ (complexHessian w x).det.re := by
  obtain ⟨ht,hH⟩ := tilt_hessian hv 0 (-a) 0
  rw [neg_smul, sub_neg_eq_add] at hH
  have hl : IsLocalMin (fun y => w y - tilt v 0 (-a) 0 y) x := by
    filter_upwards [hm] with y hy
    simp only [tilt,dist_zero_right]
    change v y - w y + a * ‖y‖^2 ≤ v x - w x + a * ‖x‖^2 at hy
    linarith only [hy]
  have htP : (complexHessian (tilt v 0 (-a) 0) x).PosDef := by
    rw [hH]
    exact hp.add_posSemidef (Matrix.PosSemidef.one.smul ha.le)
  have hle := det_re_add_ge htP (hessian_comparison hw ht hl)
  rw [add_sub_cancel, hH] at hle
  let d := (complexHessian v x).det.re
  have hd : 0 < d := (RCLike.pos_iff.mp hp.det_pos).1
  let g := d ^ (n:ℝ)⁻¹
  have hg : 0 ≤ g := Real.rpow_nonneg hd.le _
  have he : g ^ n = d := Real.rpow_inv_natCast_pow hd.le hn.ne'
  have hsum : g ^ n + a ^ n ≤ (g+a)^n := by
    simpa only [Real.rpow_natCast] using
      Real.add_rpow_le_rpow_add hg ha.le (show (1:ℝ) ≤ n by exact_mod_cast hn)
  exact (congrArg (· + a^n) he.symm).le.trans (hsum.trans
    ((det_floor_add_scalar hn hp.posSemidef hg he.le ha).trans hle))

private theorem lower_comparison (hn : 0 < n) (he : 0 < e)
    (hw : ∀ x ∈ closedBall (0:X) 1, ContDiffAt ℝ 2 w x)
    (hp : ∀ x ∈ ball (0:X) 1, (complexHessian w x).PosDef)
    (hv : ∀ x ∈ closedBall (0:X) 1, ContDiffAt ℝ 2 v x)
    (hb : EqOn v w (sphere (0:X) 1))
    (hdet : ∀ x ∈ ball (0:X) 1,
      (complexHessian v x).det.re ≤ (complexHessian w x).det.re + e^n/2) :
    ∀ y ∈ closedBall (0:X) 1, w y - v y ≤ e := by
  let F (y : X) := w y - v y + e * ‖y‖^2
  have hc : ContinuousOn F (closedBall 0 1) :=
    (show ContinuousOn w (closedBall 0 1) from
      fun y hy => (hw y hy).continuousAt.continuousWithinAt).sub
      (show ContinuousOn v (closedBall 0 1) from
        fun y hy => (hv y hy).continuousAt.continuousWithinAt) |>.add
          (continuous_const.mul (continuous_id.norm.pow 2)).continuousOn
  intro y hy
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall (0:X) 1).exists_isMaxOn ⟨y,hy⟩ hc
  rcases (mem_closedBall_zero_iff.mp hz).eq_or_lt with heq|hi
  · have h : F y ≤ F z := hm hy
    simp only [F,hb (mem_sphere_zero_iff_norm.mpr heq),heq] at h
    linarith only [h,mul_nonneg he.le (sq_nonneg ‖y‖)]
  · have hz' := mem_ball_zero_iff.mpr hi
    have h := tilt_budget hn he (hw z hz) (hp z hz') (hv z hz)
      (hm.isLocalMax (closedBall_mem_nhds_of_mem hz'))
    linarith only [h,hdet z hz',pow_pos he n]

/-- On the inner ball the weak solution bounds the tilted smooth
competitor by its boundary maximum. -/
theorem inner_maximum (hn : 0 < n) (he : 0 < e)
    (hs : BTSolution (interiorBall (0:X)) u f)
    (hu : ContinuousOn u (ball (0:X) 2))
    (hf : ∀ x ∈ ball (0:X) 1, UpperSemicontinuousAt f x)
    (hb : 0 < b) (hsrc : ∀ x ∈ ball (0:X) 1, f x < (b ^ (n:ℝ)⁻¹ + e)^n)
    (hv : ∀ x ∈ closedBall (0:X) 1, ContDiffAt ℝ 2 v x)
    (hp : ∀ x ∈ ball (0:X) 1, (complexHessian v x).PosDef)
    (hd : ∀ x ∈ ball (0:X) 1, b ≤ (complexHessian v x).det.re) :
    ∀ x ∈ closedBall (0:X) (3/4), ∃ z ∈ sphere (0:X) (3/4),
      v x - u x ≤ v z - u z + e := by
  let F (y : X) := v y - u y + e * ‖y‖^2
  have hsub : closedBall (0:X) (3/4) ⊆ ball (0:X) 1 :=
    closedBall_subset_ball (by norm_num)
  have hi : ball (0:X) 1 ⊆ ball (0:X) 2 := ball_subset_ball (by norm_num)
  have hc : ContinuousOn F (closedBall 0 (3/4)) := by
    have hc' : ContinuousOn v (closedBall 0 (3/4)) :=
      fun y hy => (hv y (ball_subset_closedBall (hsub hy))).continuousAt.continuousWithinAt
    exact (hc'.sub (hu.mono (hsub.trans hi))).add
      (continuous_const.mul (continuous_id.norm.pow 2)).continuousOn
  intro x hx
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall (0:X) (3/4)).exists_isMaxOn ⟨x,hx⟩ hc
  rcases (mem_closedBall_zero_iff.mp hz).eq_or_lt with heq|hz'
  · refine ⟨z,mem_sphere_zero_iff_norm.mpr heq,?_⟩
    have h : F x ≤ F z := hm hx
    unfold F at h
    rw [heq] at h
    linarith only [he,h,mul_nonneg he.le (sq_nonneg ‖x‖)]
  have hloc : IsLocalMax F z :=
    hm.isLocalMax (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hz'))
  let c := v z + e * ‖z‖^2 - u z
  obtain ⟨ht,hH⟩ := tilt_hessian (hv z (ball_subset_closedBall (hsub hz))) 0 (-e) c
  rw [neg_smul,sub_neg_eq_add] at hH
  have htP : (complexHessian (tilt v 0 (-e) c) z).PosDef := by
    rw [hH]
    exact (hp z (hsub hz)).add_posSemidef (Matrix.PosSemidef.one.smul he.le)
  have heq : tilt v 0 (-e) c z = u z := by simp only [tilt,c,dist_zero_right]; ring
  have htU : ∀ᶠ y in 𝓝 z, tilt v 0 (-e) c y ≤ u y := by
    filter_upwards [hloc] with y hy
    simp only [tilt,c,dist_zero_right]
    change F y ≤ F z at hy
    unfold F at hy
    linarith only [hy]
  have hdet := hs.lower_det hn hu (hi (hsub hz)) (hf z (hsub hz)) ht htP heq htU
  rw [hH] at hdet
  have h₁ := det_floor_add_scalar hn (hp z (hsub hz)).posSemidef
    (Real.rpow_nonneg hb.le (n:ℝ)⁻¹)
    ((Real.rpow_inv_natCast_pow hb.le hn.ne').le.trans (hd z (hsub hz))) he
  exact ((hsrc z (hsub hz)).not_ge (h₁.trans hdet)).elim

/-- The error bound is independent of the Hessians of both auxiliary
functions and of the size of the outer constant. -/
theorem local_comparison (hn : 0 < n) (he : 0 < e)
    (hs : BTSolution (interiorBall (0:X)) u f)
    (hu : ContinuousOn u (ball (0:X) 2))
    (hf : ∀ x ∈ ball (0:X) 1, UpperSemicontinuousAt f x)
    (hb : 0 < b) (hsrc : ∀ x ∈ ball (0:X) 1, f x < (b ^ (n:ℝ)⁻¹ + e)^n)
    (hw : ∀ x ∈ closedBall (0:X) 1, ContDiffAt ℝ 2 w x)
    (hwp : ∀ x ∈ ball (0:X) 1, (complexHessian w x).PosDef)
    (hnear : ∀ x ∈ closedBall (0:X) (3/4), |w x - u x| ≤ e)
    (hv : ∀ x ∈ closedBall (0:X) 1, ContDiffAt ℝ 2 v x)
    (hp : ∀ x ∈ ball (0:X) 1, (complexHessian v x).PosDef)
    (hd : ∀ x ∈ ball (0:X) 1, b ≤ (complexHessian v x).det.re)
    (heq : EqOn v w (sphere (0:X) 1))
    (hout : ∀ x ∈ ball (0:X) 1, x ∉ ball (0:X) (1/2) →
      (complexHessian w x).det.re ≤ (complexHessian v x).det.re)
    (hdet : ∀ x ∈ ball (0:X) 1,
      (complexHessian v x).det.re ≤ (complexHessian w x).det.re + e^n/2) :
    ∀ y ∈ closedBall (0:X) (3/4), |v y - u y| ≤ 17 * e := by
  let F (y : X) := v y - w y + (16*e) * ‖y‖^2
  have hc : ContinuousOn F (closedBall 0 1) := by
    have hc₁ : ContinuousOn v (closedBall 0 1) :=
      fun y hy => (hv y hy).continuousAt.continuousWithinAt
    have hc₂ : ContinuousOn w (closedBall 0 1) :=
      fun y hy => (hw y hy).continuousAt.continuousWithinAt
    exact (hc₁.sub hc₂).add
      (continuous_const.mul (continuous_id.norm.pow 2)).continuousOn
  have hsub : closedBall (0:X) (3/4) ⊆ closedBall (0:X) 1 :=
    closedBall_subset_closedBall (by norm_num)
  intro y hy
  apply abs_le.mpr
  constructor
  · have hl := lower_comparison hn he hw hwp hv heq hdet y (hsub hy)
    linarith only [he,hl,(abs_le.mp (hnear y hy)).1]
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall (0:X) 1).exists_isMaxOn ⟨y,hsub hy⟩ hc
  rcases (mem_closedBall_zero_iff.mp hx).eq_or_lt with hbd|hi
  · have h : F y ≤ F x := hm (hsub hy)
    unfold F at h
    rw [heq (mem_sphere_zero_iff_norm.mpr hbd),hbd] at h
    linarith only [h,(abs_le.mp (hnear y hy)).2,mul_nonneg he.le (sq_nonneg ‖y‖)]
  have hx' := mem_ball_zero_iff.mpr hi
  by_cases h : x ∈ ball (0:X) (1/2)
  · have ha : x ∈ closedBall (0:X) (3/4) :=
      ball_subset_closedBall (ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 3/4) h)
    obtain ⟨z,hz,hxz⟩ := inner_maximum hn he hs hu hf hb hsrc hv hp hd x ha
    have hz' := sphere_subset_closedBall hz
    have hle : F z ≤ F x := hm (hsub hz')
    unfold F at hle
    rw [mem_sphere_zero_iff_norm.mp hz] at hle
    have hnle := pow_le_pow_left₀ (norm_nonneg x) (mem_ball_zero_iff.mp h).le 2
    linarith only [hxz,hle,(abs_le.mp (hnear x ha)).1,
      (abs_le.mp (hnear z hz')).2,he,mul_le_mul_of_nonneg_left hnle he.le]
  have ht : 0 < 16 * e := by positivity
  have ht' := tilt_budget hn ht (hv x hx) (hp x hx') (hw x hx)
    (hm.isLocalMax (closedBall_mem_nhds_of_mem hx'))
  linarith only [ht',hout x hx' h,pow_pos ht n]

end PDEWeak.LLZ
