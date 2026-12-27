import PDEWeak.LLZSolve

/-!
# Cutting off the determinant of the reference potential

The new density is frozen on the three-eighths ball and agrees with the
reference determinant outside the half ball. We solve with the reference
boundary constant and retain the polynomial bound for the real Hessian.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Metric Set
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian complexHessian_add complexHessian_const)
open scoped ComplexOrder ContDiff
noncomputable section
namespace PDEWeak.Localization
variable {n : ℕ} {b K m : ℝ}
local notation "X" => ComplexModel n

private def cutoff (x : X) : ℝ := max 0 (min 1 (8*‖x‖-3))

private theorem cutoff_lip (x y : X) : |cutoff x - cutoff y| ≤ 8 * dist y x := by
  have hf : LipschitzWith 8 (fun z : X => 8*‖z‖-3) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro z w
    rw [Real.dist_eq,sub_sub_sub_cancel_right,← mul_sub,abs_mul,dist_eq_norm]
    simpa using mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le z w) (by norm_num : (0:ℝ) ≤ 8)
  have h : LipschitzWith 8 (cutoff (n := n)) := (hf.const_min 1).const_max 0
  have h' := h.dist_le_mul x y
  rw [Real.dist_eq, dist_comm x y] at h'
  norm_num at h'
  exact h'

private theorem cut_density (d : X → ℝ) (hb : 0 < b)
    (hd : ∀ x ∈ closedBall (0:X) 1, b ≤ d x)
    (hs : ∀ x ∈ closedBall (0:X) 1, |d x| ≤ K)
    (hl : ∀ x ∈ closedBall (0:X) 1, ∀ y ∈ closedBall (0:X) 1,
      |d y - d x| ≤ K * dist y x) :
    ∃ g : X → ℝ, (∀ x ∈ closedBall (0:X) 1, b ≤ g x ∧ g x ≤ d x) ∧
      (∀ x ∈ closedBall (0:X) 1, ∀ y ∈ closedBall (0:X) 1,
        |g x - g y| ≤ 9*K * dist y x) ∧
      (∀ x ∈ closedBall (0:X) (3/8), g x = b) ∧
      (∀ x : X, x ∉ ball (0:X) (1/2) → g x = d x) := by
  let g (x : X) := b + cutoff x * (d x - b)
  have hc (x : X) : 0 ≤ cutoff x := le_max_left _ _
  have hc' (x : X) : cutoff x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  refine ⟨g,?_,?_,?_,?_⟩
  · intro x hx
    have hp := sub_nonneg.mpr (hd x hx)
    exact ⟨le_add_of_nonneg_right (mul_nonneg (hc x) hp), by
      unfold g
      linarith only [mul_le_mul_of_nonneg_right (hc' x) hp]⟩
  · intro x hx y hy
    have h1 : |cutoff x * (d x - d y)| ≤ K * dist y x := by
      rw [abs_mul,abs_of_nonneg (hc x),abs_sub_comm (d x)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hc' x)).trans (hl x hx y hy)
    have h2 : |(cutoff x - cutoff y) * (d y - b)| ≤ 8 * dist y x * K := by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hd y hy))]
      exact mul_le_mul (cutoff_lip x y)
        ((sub_le_self _ hb.le).trans (le_abs_self _ |>.trans (hs y hy)))
        (sub_nonneg.mpr (hd y hy)) (by positivity)
    rw [show g x - g y = cutoff x * (d x - d y) +
      (cutoff x - cutoff y) * (d y - b) by unfold g; ring]
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  · intro x hx
    have h : 8*‖x‖-3 ≤ 0 := by linarith only [mem_closedBall_zero_iff.mp hx]
    simp [g,cutoff,max_eq_left (min_le_of_right_le h)]
  intro x hx
  have h : 1 ≤ 8*‖x‖-3 := by
    rw [mem_ball_zero_iff,not_lt] at hx
    linarith only [hx]
  simp [g,cutoff,min_eq_left h]

/-- Dirichlet solution suitable for the two local comparisons. -/
theorem solve_cutoff (hn : 2 ≤ n) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ K b δ c : ℝ, 1 ≤ K → m ≤ b → 0 < δ → δ ≤ 1 →
      ∀ w : X → ℝ, (∀ x ∈ closedBall (0:X) 1, b ≤ (complexHessian w x).det.re) →
      EqOn w (fun _ => c) (sphere 0 1) →
      (∀ x ∈ closedBall 0 1, |(complexHessian w x).det.re| ≤ K) →
      (∀ x ∈ closedBall 0 1, ∀ y ∈ closedBall 0 1,
        |(complexHessian w y).det.re - (complexHessian w x).det.re| ≤ K * dist y x) →
      ∃ v : X → ℝ, ContDiff ℝ ∞ v ∧ EqOn v w (sphere 0 1) ∧
        (∀ x ∈ ball 0 1, (complexHessian v x).PosDef) ∧
        (∀ x ∈ ball 0 (1/4), (complexHessian v x).det.re = b) ∧
        (∀ x ∈ ball 0 1, x ∉ ball 0 (1/2) →
          (complexHessian w x).det.re ≤ (complexHessian v x).det.re) ∧
        (∀ x ∈ ball 0 1, b ≤ (complexHessian v x).det.re ∧
          (complexHessian v x).det.re ≤ (complexHessian w x).det.re + δ) ∧
        (∀ x ∈ ball 0 1, ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ C*(9*K/δ)^N) := by
  obtain ⟨C,hC,N,h⟩ := llz_solve hn hm
  refine ⟨C,hC,N,?_⟩
  intro K b δ c hK hb hδ hδ' w hd he hs hl
  obtain ⟨g,hg,hgl,hgc,hgo⟩ :=
    cut_density (fun x => (complexHessian w x).det.re) (hm.trans_le hb) hd hs hl
  have hg' (x : X) (hx : x ∈ closedBall (0:X) 1) : b ≤ g x ∧ g x ≤ 9*K :=
    ⟨(hg x hx).1,(hg x hx).2.trans (((le_abs_self _).trans (hs x hx)).trans (by linarith))⟩
  obtain ⟨v,hv,heq,hp,hcore,hout,hall,hpoly⟩ :=
    h (9*K) b δ (by linarith) hb hδ hδ' g hg' hgl hgc
  let u := v + fun _ => c
  have hu : ContDiff ℝ ∞ u := hv.add contDiff_const
  have hv2 : ContDiff ℝ 2 v := hv.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hH (x : X) : complexHessian u x = complexHessian v x := by
    unfold u
    rw [complexHessian_add hv2.contDiffAt contDiffAt_const,complexHessian_const,add_zero]
  have hD : fderiv ℝ u = fderiv ℝ v := by
    funext x
    exact fderiv_add_const (f := v) c
  refine ⟨u,hu,?_,fun x hx => (hH x).symm ▸ hp x hx,?_,?_,?_,?_⟩
  · intro x hx
    change v x + c = w x
    rw [heq x hx,zero_add,he hx]
  · intro x hx
    rw [hH,hcore x hx]
  · intro x hx hx'
    rw [hH,← hgo x hx']
    exact hout x hx hx'
  · intro x hx
    rw [hH]
    exact ⟨(hall x hx).1,(hall x hx).2.trans
      (add_le_add_left (hg x (ball_subset_closedBall hx)).2 _)⟩
  intro x hx
  rw [hD]
  exact hpoly x hx

end PDEWeak.Localization
