import PDEWeak.LLZCampanatoJets
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# From quadratic expansions to Hölder continuous Hessians

At two centres a distance d apart, compare the polynomials on the
ball of radius d about the second centre. This recovers the derivative
of the linear coefficient and a local Hölder estimate for the quadratic
coefficient. Repeated bisection extends the estimate across the unit ball.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Metric Set Filter Asymptotics
open scoped Topology ContDiff
noncomputable section
namespace PDEWeak.Campanato

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {o x y : E} {u : E → ℝ} {L : E → E →L[ℝ] ℝ} {H : E → Hess E} {β C R : ℝ}

/-- A Taylor expansion with a specified remainder, without assuming
that either of the coefficient fields is differentiable. -/
def Taylor (u : E → ℝ) (x : E) (A : E →L[ℝ] ℝ) (P : Hess E) (β C R : ℝ) : Prop :=
  (∀ v w, P v w = P w v) ∧ ∀ z ∈ closedBall x R,
    |u z - poly (u x) A P (z-x)| ≤ C * dist z x ^ (2+β)

theorem Taylor.hasFDerivAt {A : E →L[ℝ] ℝ} {P : Hess E}
    (h : Taylor u x A P β C R) (hβ : 0 < β) (hR : 0 < R) :
    HasFDerivAt u A x := by
  have hc : Continuous (fun y : E => C * dist y x * dist y x ^ β + (1/2:ℝ)*‖P‖*dist y x) := by
    have hh := (continuous_id.dist (continuous_const (y := x))).rpow_const
      (fun _ => Or.inr hβ.le)
    fun_prop
  rw [hasFDerivAt_iff_isLittleO,isLittleO_iff]
  intro ε hε
  have he : ∀ᶠ y in 𝓝 x, C * dist y x * dist y x ^ β + (1/2:ℝ)*‖P‖*dist y x < ε :=
    (hc.tendsto x).eventually (gt_mem_nhds (by simpa))
  filter_upwards [he,closedBall_mem_nhds x hR] with y hy hy'
  rw [Real.norm_eq_abs,← dist_eq_norm]
  have h1 := h.2 y hy'
  rw [Real.rpow_add_of_nonneg dist_nonneg (by norm_num : (0:ℝ) ≤ 2) hβ.le,
    Real.rpow_two] at h1
  have h2 := eval_norm_bound P (y-x)
  rw [← dist_eq_norm] at h2
  unfold poly at h1
  obtain ⟨hlo,hhi⟩ := abs_le.mp h1
  obtain ⟨hl,hu⟩ := abs_le.mp h2
  have hb := mul_le_mul_of_nonneg_right hy.le (dist_nonneg : 0 ≤ dist y x)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Taylor.near {A B : E →L[ℝ] ℝ} {P Q : Hess E}
    (hx : Taylor u x A P β C R) (hy : Taylor u y B Q β C R)
    (hβ : 0 < β) (hC : 0 < C) (hd : 0 < dist y x) (hr : dist y x ≤ R/2) :
    ‖B-A-P (y-x)‖ ≤ (2*C*2^(2+β)) * dist y x ^ β * dist y x ∧
    ‖Q-P‖ ≤ (8*C*2^(2+β)) * dist y x ^ β := by
  let K := 2*C*(2*dist y x)^(2+β)
  have hcomp : ∀ z, ‖z‖ ≤ dist y x →
      |poly (u x) A P (y-x+z) - poly (u y) B Q z| ≤ K := by
    intro z hz
    have hyz : dist (y+z) y ≤ 2*dist y x := by
      rw [dist_eq_norm, add_sub_cancel_left]
      linarith
    have hxz : dist (y+z) x ≤ 2*dist y x := by
      have he : dist (y+z) y = ‖z‖ := by rw [dist_eq_norm, add_sub_cancel_left]
      linarith [dist_triangle (y+z) y x]
    have hxy : 2*dist y x ≤ R := by linarith
    have h1 := (hx.2 _ (mem_closedBall.mpr (hxz.trans hxy))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hxz (by positivity)) hC.le)
    have h2 := (hy.2 _ (mem_closedBall.mpr (hyz.trans hxy))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hyz (by positivity)) hC.le)
    rw [show y+z-x = y-x+z by abel,abs_le] at h1
    rw [add_sub_cancel_left,abs_le] at h2
    unfold K
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨h1,h2⟩ := compare_coeff hd (by unfold K; positivity) hx.1 hy.1 (y-x) hcomp
  refine ⟨h1.trans_eq ?_,h2.trans_eq ?_⟩ <;>
    unfold K <;> rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hd.le,
      Real.rpow_add hd, Real.rpow_two (dist y x)] <;> field_simp
  ring

private theorem derivative_of_taylor
    (hβ : 0 < β) (hC : 0 < C) (hR : 0 < R)
    (h : ∀ x ∈ ball o 1, Taylor u x (L x) (H x) β C R)
    (hx : x ∈ ball o 1) : HasFDerivAt (fderiv ℝ u) (H x) x := by
  have hc : Continuous (fun y : E => (2*C*2^(2+β)) * dist y x ^ β) :=
    continuous_const.mul ((continuous_id.dist continuous_const).rpow_const (fun _ => Or.inr hβ.le))
  rw [hasFDerivAt_iff_isLittleO,isLittleO_iff]
  intro ε hε
  have he : ∀ᶠ y in 𝓝 x, (2*C*2^(2+β)) * dist y x ^ β < ε :=
    (hc.tendsto x).eventually (gt_mem_nhds (by simp [Real.zero_rpow hβ.ne',hε]))
  filter_upwards [he,closedBall_mem_nhds x (half_pos hR),isOpen_ball.mem_nhds hx]
    with y hy hy' hy''
  rcases eq_or_ne y x with rfl | hne
  · simp
  rw [((h x hx).hasFDerivAt hβ hR).fderiv,((h y hy'').hasFDerivAt hβ hR).fderiv,
    ← dist_eq_norm y x]
  exact ((h x hx).near (h y hy'') hβ hC (dist_pos.mpr hne) (mem_closedBall.mp hy')).1.trans
    (mul_le_mul_of_nonneg_right hy.le dist_nonneg)

private theorem bisect {F : Type*} [NormedAddCommGroup F] {g : E → F} {D : ℝ}
    (hβ : 0 < β) (hD : 0 < D)
    (h : ∀ x ∈ ball o 1, ∀ y ∈ ball o 1, dist y x ≤ R →
      ‖g y-g x‖ ≤ D * dist y x ^ β) (k : ℕ) :
    ∀ x ∈ ball o 1, ∀ y ∈ ball o 1, dist y x ≤ 2^k*R →
      ‖g y-g x‖ ≤ (2^k*D) * dist y x ^ β := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro x hx y hy hd
    rw [pow_succ] at hd ⊢
    let z := midpoint ℝ x y
    have hz : z ∈ ball o 1 := (convex_ball o 1).midpoint_mem hx hy
    have h1 : dist z x = dist y x / 2 := by
      unfold z
      rw [dist_midpoint_left,dist_comm x y]
      norm_num
      ring
    have h2 : dist y z = dist y x / 2 := by
      unfold z
      rw [dist_right_midpoint,dist_comm x y]
      norm_num
      ring
    have hh := Real.rpow_le_rpow (by positivity)
      (half_le_self (dist_nonneg : 0 ≤ dist y x)) hβ.le
    have hi := ih x hx z hz (by linarith)
    have hj := ih z hz y hy (by linarith)
    rw [h1] at hi
    rw [h2] at hj
    have hle := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2^k*D)
    rw [← sub_add_sub_cancel (g y) (g z) (g x)]
    exact (norm_add_le _ _).trans (by linarith)

/-- Uniform quadratic expansions imply classical second derivatives and
a uniform Hölder bound on the real Hessian. The radius only affects the
number of bisections in the last step. -/
theorem of_taylor (o : E) (hβ : 0 < β) (hC : 0 < C) (hR : 0 < R) :
    ∃ D : ℝ, 0 < D ∧ ∀ u : E → ℝ,
      (∀ x ∈ ball o 1, ∃ A P, Taylor u x A P β C R) →
      ContDiffOn ℝ 2 u (ball o 1) ∧
      ∀ x ∈ ball o 1, ∀ y ∈ ball o 1,
        ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) x‖ ≤ D * dist y x ^ β := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2/(R/2)) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ (half_pos hR)] at hk
  let D := 8*C*2^(2+β)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨2^k*D,by positivity,?_⟩
  intro u hex
  choose! L H h using hex
  have hd (x : E) (hx : x ∈ ball o 1) := derivative_of_taylor hβ hC hR h hx
  have hh : ∀ x ∈ ball o 1, ∀ y ∈ ball o 1, dist y x ≤ R/2 →
      ‖H y-H x‖ ≤ D * dist y x ^ β := by
    intro x hx y hy hr
    rcases eq_or_ne y x with rfl | he
    · rw [← dist_eq_norm (H y) (H y),dist_self]
      positivity
    exact ((h x hx).near (h y hy) hβ hC (dist_pos.mpr he) hr).2
  have hall : ∀ x ∈ ball o 1, ∀ y ∈ ball o 1,
      ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) x‖ ≤ (2^k*D) * dist y x ^ β := by
    intro x hx y hy
    rw [(hd y hy).fderiv,(hd x hx).fderiv]
    exact bisect (g := H) (R := R/2) hβ hD hh k x hx y hy
      (by linarith [mem_ball.mp hx,mem_ball.mp hy,dist_triangle_right y x o])
  refine ⟨?_,hall⟩
  rw [show (2 : ℕ∞ω) = 1+1 by norm_num,contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  refine ⟨fun x hx => ((h x hx).hasFDerivAt hβ hR).differentiableAt.differentiableWithinAt,
    by simp,?_⟩
  rw [← zero_add (1:ℕ∞ω),contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,
    by simp,contDiffOn_zero.mpr ?_⟩
  intro x hx
  have hc : Continuous (fun y : E => (2^k*D) * dist y x ^ β) :=
    continuous_const.mul ((continuous_id.dist continuous_const).rpow_const (fun _ => Or.inr hβ.le))
  apply ContinuousAt.continuousWithinAt
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun y => (2^k*D) * dist y x ^ β) (𝓝 x) (𝓝 0) := by
    simpa only [dist_self,Real.zero_rpow hβ.ne',mul_zero] using hc.tendsto x
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  exact hall x hx y hy

end PDEWeak.Campanato
