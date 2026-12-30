import KahlerRigidity.RealInverseApproximation

/-!
# An oscillation estimate on a disc

A pair of subharmonic comparison inequalities bounds a real function
by the real part of an entire function up to a small error. A Möbius
transformation and Schwarz's lemma then give decay of oscillation
faster than the square root of the radius.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter Metric
open scoped Topology ContDiff ComplexConjugate

namespace KahlerRigidity.RealInverse

/-- Comparison against real parts of entire functions on the unit disc. -/
def DiscComparison (u : ℂ → ℝ) : Prop :=
  ∀ P : ℂ → ℂ, Differentiable ℂ P → ∀ b : ℝ,
    (∀ z ∈ sphere (0:ℂ) 1, u z - (P z).re ≤ b) →
    ∀ z ∈ closedBall (0:ℂ) 1, u z - (P z).re ≤ b

private theorem schwarz_re {P : ℂ → ℂ} (hP : Differentiable ℂ P)
    {M : ℝ} (hM : 0 < M) (hb : ∀ z ∈ closedBall (0:ℂ) 1, |(P z).re| ≤ 2*M)
    {z : ℂ} (hz : ‖z‖ ≤ 1/4096) :
    |(P z).re - (P 0).re| ≤ M/256 := by
  let A := fun w => P w - P 0
  let b : ℂ := ↑(8*M)
  have hA (w : ℂ) (hw : w ∈ ball (0:ℂ) 1) : (A w).re ≤ 4*M := by
    simp only [A,Complex.sub_re]
    linarith [(abs_le.mp (hb w (ball_subset_closedBall hw))).2,
      (abs_le.mp (hb 0 (mem_closedBall_self zero_le_one))).1]
  have hne (w : ℂ) (hw : w ∈ ball (0:ℂ) 1) : b - A w ≠ 0 := by
    intro he
    have h := congrArg Complex.re (sub_eq_zero.mp he)
    simp only [b,Complex.ofReal_re] at h
    linarith [hA w hw]
  have hle (w : ℂ) (hw : w ∈ ball (0:ℂ) 1) : ‖A w‖ ≤ ‖b - A w‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [b, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [mul_le_mul_of_nonneg_left (hA w hw) hM.le]
  let Q := fun w => A w / (b - A w)
  have hd : Differentiable ℂ A := hP.sub_const _
  have hQ : DifferentiableOn ℂ Q (ball (0:ℂ) 1) :=
    hd.differentiableOn.div (hd.const_sub b).differentiableOn hne
  have hm : MapsTo Q (ball (0:ℂ) 1) (closedBall (0:ℂ) 1) := by
    intro w hw
    rw [mem_closedBall,dist_zero_right,show Q w = A w / (b - A w) by rfl,norm_div]
    exact div_le_one_of_le₀ (hle w hw) (norm_nonneg _)
  have h := Complex.norm_le_norm_of_mapsTo_ball hQ hm (by simp [Q,A])
    (show ‖z‖ < 1 by linarith)
  change ‖A z / (b - A z)‖ ≤ ‖z‖ at h
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (hne z (mem_ball_zero_iff.mpr (by linarith))))] at h
  have hh := mul_le_mul_of_nonneg_right hz (norm_nonneg (b - A z))
  have h₁ := norm_sub_le b (A z)
  rw [show ‖b‖ = 8*M by simp [b,hM.le]] at h₁
  apply le_trans (b:=‖A z‖)
  · exact Complex.abs_re_le_norm (A z)
  linarith

/-- The radius is divided by 64 squared while the amplitude is
divided by 128. This strict gap rules out quadratic tangencies. -/
theorem disc_decay {M : ℝ} (hM : 0 < M) {u q : ℂ → ℝ}
    (hu : ContinuousOn u (sphere (0:ℂ) 1)) (hu₀ : u 0 = 0)
    (hub : ∀ z ∈ closedBall (0:ℂ) 1, |u z| ≤ M)
    (hq : ∀ z ∈ closedBall (0:ℂ) 1, 0 ≤ q z ∧ q z ≤ M/4096)
    (hp : DiscComparison (fun z => u z + q z))
    (hn : DiscComparison (fun z => -u z + q z))
    {z : ℂ} (hz : ‖z‖ ≤ 1/4096) : |u z| ≤ M/128 := by
  obtain ⟨P,hP,h⟩ := approximate hu (show 0 < M/4096 by positivity)
  have hh (w : ℂ) (hw : w ∈ closedBall (0:ℂ) 1) : |(P w).re - u w| ≤ M/2048 := by
    have hp' := hp P hP (M/2048) (fun t ht => by
      linarith [(abs_lt.mp (h t ht)).1,(hq t (sphere_subset_closedBall ht)).2]) w hw
    have hn' := hn (-P) hP.neg (M/2048) (fun t ht => by
      simp only [Pi.neg_apply,Complex.neg_re]
      linarith [(abs_lt.mp (h t ht)).2,(hq t (sphere_subset_closedBall ht)).2]) w hw
    simp only [Pi.neg_apply,Complex.neg_re] at hn'
    exact abs_le.mpr ⟨by linarith [(hq w hw).1], by linarith [(hq w hw).1]⟩
  have hb (w : ℂ) (hw : w ∈ closedBall (0:ℂ) 1) : |(P w).re| ≤ 2*M := by
    obtain ⟨ha,hb⟩ := abs_le.mp (hh w hw)
    obtain ⟨hc,hd⟩ := abs_le.mp (hub w hw)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp (schwarz_re hP hM hb hz)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hh 0 (mem_closedBall_self zero_le_one))
  obtain ⟨h₅,h₆⟩ := abs_le.mp (hh z (mem_closedBall_zero_iff.mpr (by linarith)))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end KahlerRigidity.RealInverse
