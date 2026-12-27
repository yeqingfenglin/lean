import PDEWeak.LLZSolveKernel

/-!
# A smooth density retaining its prescribed central value

Clip a Lipschitz extension to the original range and add an upward
offset of half the allowed error outside a fixed transition region.
Mollify its logarithm. The support of the kernel is small enough to
preserve the plateau and the outer one-sided inequality simultaneously.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Metric Set
open scoped ContDiff
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak.LLZ

variable {n : ℕ} {m b K δ : ℝ}
local notation "X" => ComplexModel n

private theorem clipped_extension {g : X → ℝ} (hK : 1 ≤ K)
    (hg : ∀ x ∈ closedBall (0:X) 1, b ≤ g x ∧ g x ≤ K)
    (hl : ∀ x ∈ closedBall (0:X) 1, ∀ y ∈ closedBall (0:X) 1,
      |g x-g y| ≤ K * dist y x) :
    ∃ F : X → ℝ, Continuous F ∧ EqOn g F (closedBall 0 1) ∧
      (∀ x, b ≤ F x ∧ F x ≤ K) ∧ ∀ x y, |F y-F x| ≤ K*dist y x := by
  have hb := hg 0 (mem_closedBall_self zero_le_one)
  let k : NNReal := ⟨K,zero_le_one.trans hK⟩
  have hh : LipschitzOnWith k g (closedBall 0 1) := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr ?_
    intro x hx y hy
    rw [Real.dist_eq,dist_comm x y]
    exact hl x hx y hy
  obtain ⟨G,hG,he⟩ := hh.extend_real
  let F (x : X) := max (min (G x) K) b
  have hF : LipschitzWith k F := (hG.min_const K).max_const b
  refine ⟨F,hF.continuous,?_,fun x => ⟨le_max_right _ _,
    max_le (min_le_right _ _) (hb.1.trans hb.2)⟩,?_⟩
  · intro x hx
    unfold F
    rw [← he hx,min_eq_left (hg x hx).2,max_eq_left (hg x hx).1]
  intro x y
  rw [← Real.dist_eq]
  exact hF.dist_le_mul y x

theorem ratio_ge_one (hK : 1 ≤ K) (hδ : 0 < δ) (hδ' : δ ≤ 1) : 1 ≤ K/δ :=
  (one_le_div hδ).mpr (hδ'.trans hK)

private theorem offset_density {g : X → ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hg : ∀ x ∈ closedBall (0:X) 1, b ≤ g x ∧ g x ≤ K)
    (hl : ∀ x ∈ closedBall (0:X) 1, ∀ y ∈ closedBall (0:X) 1,
      |g x-g y| ≤ K * dist y x)
    (hp : ∀ x ∈ closedBall (0:X) (3/8), g x = b) :
    ∃ F : X → ℝ, Continuous F ∧ (∀ x, b ≤ F x ∧ F x ≤ 2*(K/δ)) ∧
      (∀ x ∈ ball (0:X) 1, ∀ y ∈ closedBall x (16*(K/δ))⁻¹,
        F y ≤ g x + δ ∧ (x ∉ ball 0 (1/2) → g x ≤ F y)) ∧
      (∀ x ∈ ball (0:X) (1/4), ∀ y ∈ closedBall x (16*(K/δ))⁻¹, F y = b) := by
  obtain ⟨G,hG,he,hb,hL⟩ := clipped_extension hK hg hl
  let φ : ContDiffBump (0:X) := ⟨5/16,7/16,by norm_num,by norm_num⟩
  let F (y : X) := G y + (δ/2)*(1-φ y)
  have ht := ratio_ge_one hK hδ hδ'
  have hk : 0 < K := one_pos.trans_le hK
  have hr : (16*(K/δ))⁻¹ ≤ 1/16 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hb' (y : X) : 0 ≤ (δ/2)*(1-φ y) ∧ (δ/2)*(1-φ y) ≤ δ/2 :=
    ⟨mul_nonneg (half_pos hδ).le (sub_nonneg.mpr φ.le_one),
      mul_le_of_le_one_right (half_pos hδ).le (sub_le_self _ φ.nonneg)⟩
  refine ⟨F,hG.add (continuous_const.mul (continuous_const.sub φ.continuous)),?_,?_,?_⟩
  · intro y
    have hle : K ≤ K/δ := le_div_self hk.le hδ hδ'
    unfold F
    obtain ⟨hb1,hb2⟩ := hb y
    obtain ⟨h1,h2⟩ := hb' y
    constructor <;> linarith
  · intro x hx y hy
    have hd := mem_closedBall.mp hy
    have err := (hL x y).trans (mul_le_mul_of_nonneg_left hd hk.le)
    rw [← he (ball_subset_closedBall hx),
      show K*(16*(K/δ))⁻¹ = δ/16 by field_simp,abs_le] at err
    unfold F
    refine ⟨by linarith [(hb' y).2],fun ho => ?_⟩
    rw [mem_ball,not_lt] at ho
    have hy' : φ.rOut ≤ dist y 0 := by
      change (7:ℝ)/16 ≤ dist y 0
      linarith [dist_triangle x y 0,dist_comm x y]
    rw [φ.zero_of_le_dist hy']
    linarith
  intro x hx y hy
  have hy' : y ∈ closedBall (0:X) φ.rIn := by
    change dist y 0 ≤ 5/16
    linarith [mem_closedBall.mp hy,mem_ball.mp hx,dist_triangle y x 0]
  have hy'' : y ∈ closedBall (0:X) (3/8) :=
    closedBall_subset_closedBall (show φ.rIn ≤ 3/8 by show (5:ℝ)/16 ≤ 3/8; norm_num) hy'
  unfold F
  rw [φ.one_of_mem_closedBall hy',← he (closedBall_subset_closedBall
    (show (3:ℝ)/8 ≤ 1 by norm_num) hy''),hp y hy'']
  ring

private theorem log_interval {q a d : ℝ} (hq : 0 < q) {F : X → ℝ} (hf : Continuous F)
    (hp : ∀ y, 0 < F y) (ha : 0 < a) (hd : 0 < d) {z : X}
    (h : ∀ y ∈ closedBall z q⁻¹, a ≤ F y ∧ F y ≤ d) :
    a ≤ Real.exp (smoothLog q (Real.log ∘ F) z) ∧ Real.exp (smoothLog q (Real.log ∘ F) z) ≤ d := by
  have hc : Continuous (Real.log ∘ F) := hf.log (fun y => (hp y).ne')
  have hs := smoothLog_interval hq hc (z := z) (a := Real.log a) (b := Real.log d)
    (fun y hy => ⟨Real.log_le_log ha (h y hy).1,Real.log_le_log (hp y) (h y hy).2⟩)
  exact ⟨(Real.exp_log ha).symm.le.trans (Real.exp_le_exp.mpr hs.1),
    (Real.exp_le_exp.mpr hs.2).trans_eq (Real.exp_log hd)⟩

/-- The three pointwise conditions are imposed on the *exponential* of
the regularized input for the smooth Dirichlet problem. -/
theorem log_data {g : X → ℝ} (hm : 0 < m)
    (hK : 1 ≤ K) (hb : m ≤ b) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hg : ∀ x ∈ closedBall (0:X) 1, b ≤ g x ∧ g x ≤ K)
    (hl : ∀ x ∈ closedBall (0:X) 1, ∀ y ∈ closedBall (0:X) 1,
      |g x-g y| ≤ K * dist y x)
    (hp : ∀ x ∈ closedBall (0:X) (3/8), g x = b) :
    ∃ V : X → ℝ, Continuous V ∧ (∀ x, ‖V x‖ ≤ (2+|Real.log m|)*(K/δ)) ∧
      let f := fun x => Real.exp (smoothLog (16*(K/δ)) V x)
      (∀ x ∈ ball (0:X) (1/4), f x = b) ∧
      (∀ x ∈ ball (0:X) 1, x ∉ ball 0 (1/2) → g x ≤ f x) ∧
      (∀ x ∈ ball (0:X) 1, b ≤ f x ∧ f x ≤ g x+δ) := by
  obtain ⟨F,hF,hb',he,hc⟩ := offset_density hK hδ hδ' hg hl hp
  have ht := ratio_ge_one hK hδ hδ'
  have hq : 0 < 16*(K/δ) := mul_pos (by norm_num) (one_pos.trans_le ht)
  have hb0 := hm.trans_le hb
  have hf (x : X) := hb0.trans_le (hb' x).1
  refine ⟨Real.log ∘ F,hF.log (fun x => (hf x).ne'),?_,?_,?_,?_⟩
  · intro y
    rw [Function.comp_apply,Real.norm_eq_abs,abs_le]
    have hlo := Real.log_le_log hm (hb.trans (hb' y).1)
    have hup := (Real.log_le_sub_one_of_pos (hf y)).trans (sub_le_sub_right (hb' y).2 1)
    have ha := le_mul_of_one_le_right (abs_nonneg (Real.log m)) ht
    constructor <;> linarith [neg_le_abs (Real.log m),abs_nonneg (Real.log m)]
  · intro x hx
    have h := log_interval hq hF hf hb0 hb0 (z := x) (fun y hy => (hc x hx y hy) ▸ ⟨le_rfl,le_rfl⟩)
    exact le_antisymm h.2 h.1
  · intro x hx ho
    have hx' := hb0.trans_le (hg _ (ball_subset_closedBall hx)).1
    exact (log_interval hq hF hf hx' (add_pos hx' hδ) (z := x)
      (fun y hy => ⟨(he x hx y hy).2 ho,(he x hx y hy).1⟩)).1
  intro x hx
  have hx' := hb0.trans_le (hg _ (ball_subset_closedBall hx)).1
  exact log_interval hq hF hf hb0 (add_pos hx' hδ) (z := x)
    (fun y hy => ⟨(hb' y).1,(he x hx y hy).1⟩)

end PDEWeak.LLZ
