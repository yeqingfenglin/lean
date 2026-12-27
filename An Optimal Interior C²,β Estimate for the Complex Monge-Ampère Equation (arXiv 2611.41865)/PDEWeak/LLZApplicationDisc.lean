import PDEWeak.LLZApplication
import PDEWeak.FrozenComparison

/-!
# Li–Li–Zhang in complex dimension one

A real harmonic function on the complex line has zero complex Hessian.
Adding the radial quadratic term at the centre turns each harmonic
replacement into a comparison function for the frozen density. The
dyadic and Campanato estimates apply without first differentiating the
weak equation or using any threshold on the gradient exponent.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
open Metric Filter Set InteriorCMA Laplacian
open scoped ComplexOrder ContDiff RealInnerProductSpace Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian complexHessian_isHermitian)
noncomputable section
namespace PDEWeak
namespace LLZDisc
open Campanato

local notation "X" => ComplexModel 1
variable {β r C b L : ℝ} {p : X} {u v f : X → ℝ}

private theorem harmonic_hessian (hv : ContDiff ℝ 2 v) (hΔ : ∀ x, Δ v x = 0) (x : X) :
    complexHessian v x = 0 := by
  have ht : (complexHessian v x).trace.re = 0 := by
    linarith only [laplacian_trace hv x,hΔ x]
  have hzero : (complexHessian v x 0 0).re = 0 := by
    simpa [Matrix.trace] using ht
  have he : ((complexHessian v x 0 0).re : ℂ) = complexHessian v x 0 0 :=
    (complexHessian_isHermitian hv.contDiffAt).coe_re_apply_self 0
  ext i j : 1
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, ← he, hzero]
  simp

private theorem restore (h : Approx (tilt u p b 0) p r C) : Approx u p r C := by
  obtain ⟨c,A,P,hP,h⟩ := h
  let H : Hess X := (2*b) • innerSL ℝ
  have hh (z w : X) : H z w = 2*b*⟪z,w⟫ := rfl
  have hs (z w : X) : H z w = H w z := by rw [hh,hh,real_inner_comm]
  refine ⟨c,A,P+H,fun z w => by simp only [add_apply,hP z w,hs z w],?_⟩
  intro y hy
  have he : u y - poly c A (P+H) (y-p) = tilt u p b 0 y - poly c A P (y-p) := by
    simp only [poly,tilt,add_apply,hh,real_inner_self_eq_norm_sq,dist_eq_norm]
    ring
  rw [he]
  exact h y hy

private theorem replacement {Ω : TopologicalSpace.Opens X}
    (h : BTSolution Ω u f) (hu : ContinuousOn u Ω) (hf : ∀ x ∈ Ω, ContinuousAt f x)
    (hr : 0 < r) (hs : closedBall p r ⊆ Ω) (hp : 0 < f p)
    (hβ : 0 < β) (hC : 0 < C)
    (hh : ∀ y ∈ ball p r, |f y - f p| ≤ C*dist y p ^ β) :
    ∃ v : X → ℝ, ContDiff ℝ ∞ v ∧ (∀ x, Δ v x = 0) ∧
      ∀ y ∈ closedBall p r, |tilt u p (f p) 0 y - v y| ≤ 2*C*r^(2+β) := by
  have hc : ContinuousOn (tilt u p (f p) 0) (closedBall p r) :=
    ((hu.mono hs).sub (continuous_const.mul
      ((continuous_id.dist continuous_const).pow 2)).continuousOn).sub continuousOn_const
  obtain ⟨v,hv,hΔ,hb⟩ := LLZPoisson.harmonic_boundary hc hr
    (show 0 < C*r^(2+β) by positivity)
  have hv' := contDiff_infty.mp hv 2
  let w := tilt v p (-(f p)) 0
  have hw (x : X) : ContDiffAt ℝ 2 w x := (tilt_hessian hv'.contDiffAt p _ _).1
  have he (x : X) : complexHessian w x = f p • (1 : Herm 1) := by
    unfold w
    rw [(tilt_hessian hv'.contDiffAt p _ _).2,harmonic_hessian hv' hΔ,neg_smul]
    simp
  have he' (x : X) : u x - w x = tilt u p (f p) 0 x - v x := by
    unfold w tilt
    ring
  have ht : ∀ y ∈ closedBall p r, |u y - w y| ≤ C*r^(2+β) + C*r^β*(r^2-dist y p^2) := by
    apply h.frozen_comparison_local (by norm_num) hu (fun _ hx => hf _ (hs (ball_subset_closedBall hx)))
      hr hs (fun x _ => (hw x).continuousAt.continuousWithinAt) (fun x _ => hw x)
    · intro x _
      rw [he]
      exact Matrix.PosSemidef.one.smul hp.le
    · intro x _
      rw [he,Matrix.det_fin_one]
      simp [Matrix.smul_apply,Complex.real_smul]
    · intro x hx
      delta root
      simp only [Nat.cast_one,inv_one,Real.rpow_one]
      exact (hh x hx).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (mem_ball.mp hx).le hβ.le) hC.le)
    · intro x hx
      rw [he']
      exact hb x hx
  refine ⟨v,hv,hΔ,?_⟩
  intro y hy
  rw [← he']
  apply (ht y hy).trans
  have hn := mul_nonneg (show 0 ≤ C*r^β by positivity) (sq_nonneg (dist y p))
  rw [Real.rpow_add hr,Real.rpow_two]
  linarith only [hn]


theorem disc_interior (o : X) {m U : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hm : 0 < m) (M : ℝ) (hL : 0 ≤ L) (hU : 0 ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ u f : X → ℝ,
      BTSolution ⟨ball o (3/2),isOpen_ball⟩ u f →
      ContinuousOn u (ball o (3/2)) →
      (∀ x ∈ ball o (3/2), |u x| ≤ U) →
      (∀ z ∈ ball o (3/2), m ≤ f z ∧ f z ≤ M) →
      (∀ x ∈ ball o (3/2), ∀ y ∈ ball o (3/2), |f x - f y| ≤ L * dist y x ^ β) →
      ContDiffOn ℝ 2 u (ball o 1) ∧ ∀ x ∈ ball o 1, ∀ y ∈ ball o 1,
        ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) x‖ ≤ C * dist y x ^ β := by
  let R : ℝ := 1/4
  have hR : 0 < R := by norm_num [R]
  let B := (U+|M|)/R^(2+β) + L + 1
  have hB : 0 < B := by unfold B; positivity
  have hl : L ≤ B := by
    unfold B
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨K,hK,h⟩ := approx_of_harmonic_replacement X hβ hβ1
  obtain ⟨C,hC,hcamp⟩ := of_approx o hβ (mul_pos hK hB) (show 0 < R/4 by positivity)
  refine ⟨C,hC,?_⟩
  intro u f hs hu hsize hf hh
  have hc (x : X) (hx : x ∈ ball o (3/2)) : ContinuousAt f x := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hg : Continuous (fun y => L * dist y x ^ β) :=
      continuous_const.mul ((Real.continuous_rpow_const hβ.le).comp
        (continuous_id.dist continuous_const))
    have hε' : L * dist x x ^ β < ε := by simpa [Real.zero_rpow hβ.ne'] using hε
    filter_upwards [isOpen_ball.mem_nhds hx,(hg.tendsto x).eventually (gt_mem_nhds hε')] with y hy h
    rw [dist_comm,Real.dist_eq]
    exact (hh x hx y hy).trans_lt h
  apply hcamp u
  intro p hp r hr hrR
  have hsub : closedBall p R ⊆ ball o (3/2) := by
    intro y hy
    apply mem_ball.mpr
    have hy' := mem_closedBall.mp hy
    unfold R at hy'
    linarith [dist_triangle y p o,mem_ball.mp hp]
  have hp' := hsub (mem_closedBall_self hR.le)
  have hp0 := hm.trans_le (hf p hp').1
  apply restore (b := f p)
  refine h p R hR _ B hB ?_ ?_ r hr hrR
  · intro y hy
    have hd : dist y p ≤ 1 := (mem_closedBall.mp hy).trans (by norm_num [R])
    have hM : |f p * dist y p ^ 2| ≤ |M| := by
      rw [abs_mul,abs_of_pos hp0,abs_of_nonneg (sq_nonneg (dist y p))]
      exact (mul_le_of_le_one_right hp0.le (pow_le_one₀ dist_nonneg hd)).trans
        ((hf p hp').2.trans (le_abs_self M))
    unfold tilt
    rw [sub_zero]
    refine (abs_sub _ _).trans ((add_le_add (hsize y (hsub hy)) hM).trans ?_)
    apply (div_le_iff₀ (by positivity : 0 < R^(2+β))).mp
    exact (le_add_of_nonneg_right hL).trans (le_add_of_nonneg_right zero_le_one)
  intro t ht htR
  have hsub' : closedBall p t ⊆ ball o (3/2) := (closedBall_subset_closedBall htR).trans hsub
  apply replacement hs hu hc ht hsub' hp0 hβ hB
  intro y hy
  rw [abs_sub_comm]
  exact (hh _ hp' _ (hsub' (ball_subset_closedBall hy))).trans
    (mul_le_mul_of_nonneg_right hl (by positivity))

end LLZDisc

theorem li_li_zhang_one (o : ComplexModel 1) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    LiLiZhangInterior o β := by
  intro η _ _ D m M L U _ hm hL hU
  obtain ⟨C,hC,h⟩ := LLZDisc.disc_interior o hβ hβ1 hm M hL hU
  refine ⟨C,hC,?_⟩
  intro u f hs hu hg
  exact h u f hs (fun _ hx => (hg.diff _ hx).continuousAt.continuousWithinAt)
    (fun x hx => (le_add_of_nonneg_right (norm_nonneg _)).trans (hu x hx))

/-- In dimension one the density is itself the trace. Higher dimensions
use the approximation model followed by linearization. -/
theorem li_li_zhang_all {n : ℕ} (o : ComplexModel n) {β : ℝ}
    (hn : 0 < n) (hβ : 0 < β) (hβ1 : β < 1)
    (approx : 2 ≤ n → LLZApproximation o β) : LiLiZhangInterior o β := by
  by_cases hn' : 2 ≤ n
  · exact li_li_zhang_of_approx o hn' hβ hβ1 (approx hn')
  have he : n = 1 := by omega
  subst n
  exact li_li_zhang_one o hβ hβ1

end PDEWeak
