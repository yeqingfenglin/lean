import PDEWeak.DoPenalty

/-!
# Interior location of a positive two-point maximum

The initial time has zero weight. If the second point lies on the
sphere, the quadratic barrier bounds the increment by 2A times the
distance. The first point cannot lie on the sphere by nonpositivity.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000

open Metric Set
open PshLines.FirstPass (ComplexModel)

namespace PDEWeak

variable {n : ℕ} {b : ℝ} {U : ℝ → ComplexModel n → ℝ} {a M m A L : ℝ}

private theorem do_penalty_continuous (hf : DoFlow b U) (h : DoControl U a M m A)
    (ha : 0 < a) (L : ℝ) :
    ContinuousOn
      (fun z : ℝ × ComplexModel n × ComplexModel n => doPenalty U a M L z.1 z.2.1 z.2.2)
      (Icc a (1/2 : ℝ) ×ˢ closedBall (0 : ComplexModel n) 1 ×ˢ closedBall (0 : ComplexModel n) 1) := by
  let K := Icc a (1/2 : ℝ) ×ˢ closedBall (0 : ComplexModel n) 1 ×ˢ closedBall (0 : ComplexModel n) 1
  have hx : ContinuousOn (fun z : ℝ × ComplexModel n × ComplexModel n => U z.1 z.2.1) K := by
    apply hf.continuous.comp (f := fun z : ℝ × ComplexModel n × ComplexModel n => (z.1,z.2.1))
      (by fun_prop)
    exact fun _ hz => ⟨⟨ha.le.trans hz.1.1,hz.1.2⟩,hz.2.1⟩
  have hy : ContinuousOn (fun z : ℝ × ComplexModel n × ComplexModel n => U z.1 z.2.2) K := by
    apply hf.continuous.comp (f := fun z : ℝ × ComplexModel n × ComplexModel n => (z.1,z.2.2))
      (by fun_prop)
    exact fun _ hz => ⟨⟨ha.le.trans hz.1.1,hz.1.2⟩,hz.2.2⟩
  unfold doPenalty
  refine ContinuousOn.sub (ContinuousOn.div (ContinuousOn.mul ?_ (hy.sub hx))
    (ContinuousOn.sub ?_ (hx.pow 2)) ?_) ?_
  · fun_prop
  · fun_prop
  · exact fun _ hz => (zero_lt_one.trans_le (h.weight hz.1 hz.2.1)).ne'
  · fun_prop

private theorem do_positive_interior (hn : 0 < n) (h : DoControl U a M m A)
    (ha : 0 < a) (hm : 0 < m) (hA : 0 < A) (hl : 2*A ≤ L)
    {t : ℝ} (ht : t ∈ Icc a (1/2 : ℝ)) {x y : ComplexModel n}
    (hx : x ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1)
    (hp : 0 < doPenalty U a M L t x y) :
    t ∈ Ioc a (1/2 : ℝ) ∧ x ∈ ball (0 : ComplexModel n) 1 ∧
      y ∈ ball (0 : ComplexModel n) 1 ∧ U t x < U t y := by
  have hL : 0 ≤ L := (by positivity : 0 ≤ 2*A).trans hl
  have hdist := mul_nonneg hL (norm_nonneg (y-x))
  have hw := h.weight ht hx
  have hpos := (lt_div_iff₀ (zero_lt_one.trans_le hw)).mp (sub_pos.mp hp)
  have h₁ := (le_mul_of_one_le_right hdist hw).trans_lt hpos
  have hta : a < t := by
    apply lt_of_le_of_ne ht.1
    intro he
    rw [← he,sub_self,zero_pow hn.ne',zero_mul] at h₁
    exact h₁.not_ge hdist
  have hdiff : 0 < U t y - U t x := pos_of_mul_pos_right (hdist.trans_lt h₁)
    (pow_nonneg (sub_nonneg.mpr ht.1) _)
  have h₂ := h₁.trans_le (mul_le_of_le_one_left hdiff.le
    (pow_le_one₀ (sub_nonneg.mpr ht.1) (by linarith [ht.2])))
  have hu := h.nonpos hm ht hy
  have hq := (h.quadratic t ht x hx).1
  refine ⟨⟨hta,ht.2⟩,mem_ball_zero_iff.mpr ?_,mem_ball_zero_iff.mpr ?_,sub_pos.mp hdiff⟩
  · apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp hx)
    intro hnorm
    rw [hnorm,one_pow,sub_self,mul_zero] at hq
    exact (sub_pos.mp hdiff).not_ge (hu.trans hq)
  · apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp hy)
    intro hnorm
    have hnorm' : 1 - ‖x‖ ≤ ‖y-x‖ := by
      rw [← hnorm]
      exact norm_sub_norm_le y x
    have hbound : U t y - U t x ≤ L * ‖y-x‖ := by
      calc
        _ ≤ A * (1-‖x‖^2) := by linarith only [hu,hq]
        _ ≤ A * (2 * ‖y-x‖) := mul_le_mul_of_nonneg_left
          (by nlinarith only [hnorm',sq_nonneg (1-‖x‖)]) hA.le
        _ = 2*A * ‖y-x‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hl (norm_nonneg _)
    exact h₂.not_ge hbound

/-- A positive value leads to an interior pair maximizing the penalty.
The final time is allowed, so a backward derivative suffices. -/
theorem do_positive_max (hn : 0 < n) (hf : DoFlow b U) (h : DoControl U a M m A)
    (ha : 0 < a) (hm : 0 < m) (hA : 0 < A) (hl : 2*A ≤ L)
    {r : ℝ} (hr : r ∈ Icc a (1/2:ℝ)) {z w : ComplexModel n}
    (hz : z ∈ closedBall 0 1) (hw : w ∈ closedBall 0 1)
    (hp : 0 < doPenalty U a M L r z w) :
    ∃ t x y, t ∈ Ioc a (1/2:ℝ) ∧ x ∈ ball (0 : ComplexModel n) 1 ∧
      y ∈ ball (0 : ComplexModel n) 1 ∧ U t x < U t y ∧
      (∀ s ∈ Icc a (1/2:ℝ), ∀ p ∈ closedBall (0 : ComplexModel n) 1,
        ∀ q ∈ closedBall (0 : ComplexModel n) 1,
          doPenalty U a M L s p q ≤ doPenalty U a M L t x y) := by
  let K := Icc a (1/2 : ℝ) ×ˢ closedBall (0 : ComplexModel n) 1 ×ˢ closedBall (0 : ComplexModel n) 1
  have hK : IsCompact K :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hwit : (r,z,w) ∈ K := ⟨hr,hz,hw⟩
  obtain ⟨⟨t,x,y⟩,⟨ht,hx,hy⟩,hmax⟩ := hK.exists_isMaxOn ⟨_,hwit⟩
    (do_penalty_continuous hf h ha L)
  obtain ⟨ht',hx',hy',hxy⟩ := do_positive_interior hn h ha hm hA hl ht hx hy
    (hp.trans_le (hmax hwit))
  exact ⟨t,x,y,ht',hx',hy',hxy,fun s hs p hp' q hq =>
    hmax (show (s,p,q) ∈ K from ⟨hs,hp',hq⟩)⟩

end PDEWeak
