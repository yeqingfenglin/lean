import PDEWeak.DoComparison

/-!
# Comparing two time rescalings of a classical flow

The potential p U(a + r/p) has the original time derivative at the
rescaled point. The spatial determinant acquires the coefficient
((1-a)p-r)^n b. Its logarithmic change between two scales is bounded
by 2n times their distance, independently of the starting time a.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric Set Filter TopologicalSpace
open scoped ComplexOrder Topology ContDiff
open KEBall.BedfordTaylor (isSmoothPshOn_of_coordinateHessian)
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian complexHessian_smul IsSmoothPshOn)

noncomputable section
namespace PDEWeak.DoFlow

variable {n : ℕ} {b a p q r : ℝ} {U : ℝ → ComplexModel n → ℝ}

private def scaled (U : ℝ → ComplexModel n → ℝ) (a p r : ℝ) :=
  p • U (a + r / p)

private theorem scaled_mem (hp : 1 ≤ p) (hr : r ∈ Icc 0 (1/2 - a)) :
    a + r / p ∈ Icc a (1/2 : ℝ) := by
  have h := div_le_self hr.1 hp
  exact ⟨le_add_of_nonneg_right (div_nonneg hr.1 (zero_le_one.trans hp)), by linarith [hr.2]⟩

private theorem scaled_continuous (h : DoFlow b U) (ha : 0 < a) (hp : 1 ≤ p) :
    ContinuousOn (Function.uncurry (scaled U a p))
      (Icc 0 (1/2 - a) ×ˢ closedBall (0 : ComplexModel n) 1) := by
  have hU : ContinuousOn (fun z : ℝ × ComplexModel n => U (a + z.1 / p) z.2)
      (Icc 0 (1/2 - a) ×ˢ closedBall (0 : ComplexModel n) 1) := by
    apply h.continuous.comp (f := fun z : ℝ × ComplexModel n => (a + z.1 / p,z.2))
      (by fun_prop)
    intro z hz
    obtain ⟨hl,hr⟩ := scaled_mem hp hz.1
    exact ⟨⟨ha.le.trans hl,hr⟩,hz.2⟩
  exact continuousOn_const.mul hU

private theorem scaled_equation (h : DoFlow b U) (ha : 0 < a) (hp : 1 ≤ p)
    (hr : r ∈ Icc 0 (1/2 - a)) {x : ComplexModel n} (hx : x ∈ ball 0 1) :
    ContDiffAt ℝ 2 (scaled U a p r) x ∧ (complexHessian (scaled U a p r) x).PosDef ∧
    ∃ d, HasDerivAt (fun s => scaled U a p s x) d r ∧
      (complexHessian (scaled U a p r) x).det.re =
        (((1-a)*p-r)^n * b) * Real.exp d := by
  have hp' := zero_lt_one.trans_le hp
  have ht : a + r / p ∈ Ioc 0 (1/2 : ℝ) :=
    ⟨ha.trans_le (scaled_mem hp hr).1,(scaled_mem hp hr).2⟩
  have hu : ContDiffAt ℝ 2 (U (a + r / p)) x :=
    ((h.smooth _ ht).contDiffAt (closedBall_mem_nhds_of_mem hx)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  obtain ⟨hpos,d,hd,he⟩ := h.equation _ ht x hx
  unfold scaled
  rw [complexHessian_smul hu]
  refine ⟨hu.const_smul p,hpos.smul (show (0 : ℂ) < p by exact_mod_cast hp'),d,?_,?_⟩
  · have hc := (hd.comp r (((hasDerivAt_id' r).div_const p).const_add a)).const_mul p
    rw [show p * (d * (1 / p)) = d by field_simp] at hc
    exact hc
  · rw [Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, he,
      show (1-a)*p-r = p*(1-(a+r/p)) by field_simp; ring, mul_pow]
    ring

private theorem scaled_rate (ha : 0 < a) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hr : r ∈ Icc 0 (1/2 - a)) (hb : 0 < b) {d e : ℝ}
    (h : (((1-a)*p-r)^n*b)*Real.exp d ≤ (((1-a)*q-r)^n*b)*Real.exp e) :
    d - e ≤ (n : ℝ) * (2 * |p-q|) := by
  have hA : 0 ≤ 1-a := by linarith [hr.1,hr.2]
  have hlo (c : ℝ) (hc : 1 ≤ c) : 1/2 ≤ (1-a)*c-r := by
    linarith [hr.2,le_mul_of_one_le_right hA hc]
  have hP : 0 < (1-a)*p-r := by linarith [hlo p hp]
  have hQ : 0 < (1-a)*q-r := by linarith [hlo q hq]
  have hdiff : (1-a)*q-r ≤ ((1-a)*p-r) * Real.exp (2 * |p-q|) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hP.le)
    have hqp : q-p ≤ |p-q| := by rw [abs_sub_comm]; exact le_abs_self _
    have h₁ := mul_le_mul_of_nonneg_left hqp hA
    have h₂ := mul_le_mul_of_nonneg_right (show 1-a ≤ 2*((1-a)*p-r) by linarith [hlo p hp])
      (abs_nonneg (p-q))
    linarith only [h₁,h₂]
  have hpow := pow_le_pow_left₀ hQ.le hdiff n
  rw [mul_pow, ← Real.exp_nat_mul] at hpow
  apply sub_le_iff_le_add.mpr
  apply Real.exp_le_exp.mp
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos hP n) hb)
  rw [Real.exp_add]
  refine h.trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hb.le)
    (Real.exp_pos e).le).trans_eq (by ring)

private theorem scaled_psh (h : DoFlow b U) (ha : 0 < a) (hp : 1 ≤ p)
    (hr : r ∈ Icc 0 (1/2 - a)) :
    IsSmoothPshOn (⟨ball 0 1,isOpen_ball⟩ : Opens (ComplexModel n)) (scaled U a p r) := by
  have ht : a + r / p ∈ Ioc 0 (1/2 : ℝ) :=
    ⟨ha.trans_le (scaled_mem hp hr).1,(scaled_mem hp hr).2⟩
  exact isSmoothPshOn_of_coordinateHessian
    (((h.smooth _ ht).mono ball_subset_closedBall).const_smul p)
    (fun _ hx => (scaled_equation h ha hp hr hx).2.1.posSemidef)

private theorem scaled_compare (h : DoFlow b U) (hn : 0 < n) (hb : 0 < b)
    {M : ℝ} (ha : 0 < a) (ha' : a < 1/2) (hM : 0 ≤ M)
    (hu : ∀ x ∈ closedBall (0 : ComplexModel n) 1, |U a x| ≤ M)
    (hl : ∀ t ∈ Icc a (1/2 : ℝ), EqOn (U t) 0 (sphere (0 : ComplexModel n) 1))
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∀ r ∈ Icc 0 (1/2-a), ∀ x ∈ closedBall (0 : ComplexModel n) 1,
      p * U (a + r/p) x - q * U (a + r/q) x ≤ (M + n) * |p-q| := by
  let L := (n : ℝ) * (2 * |p-q|)
  let F (r : ℝ) (x : ComplexModel n) :=
    scaled U a p r x - scaled U a q r x - M * |p-q| - L * r
  suffices H : ∀ r ∈ Icc 0 (1/2-a), ∀ x ∈ closedBall (0 : ComplexModel n) 1, F r x ≤ 0 by
    intro r hr x hx
    have hd : L * r ≤ (n : ℝ) * |p-q| := by
      have hL : 0 ≤ L := by unfold L; positivity
      exact (mul_le_mul_of_nonneg_left (show r ≤ 1/2 by linarith [hr.2]) hL).trans_eq
        (by unfold L; ring)
    have hf : p * U (a + r/p) x - q * U (a + r/q) x - M * |p-q| - L * r ≤ 0 :=
      H r hr x hx
    linarith only [hf,hd]
  apply parabolic_nonpos (sub_pos.mpr ha')
    ((((scaled_continuous h ha hp).sub (scaled_continuous h ha hq)).sub continuousOn_const).sub
      (continuous_const.mul continuous_fst).continuousOn)
  · intro x hx
    simp only [F,scaled,Pi.smul_apply,smul_eq_mul,zero_div,add_zero,mul_zero,sub_zero]
    rw [← sub_mul,sub_nonpos]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,mul_comm M]
    exact mul_le_mul_of_nonneg_left (hu x hx) (abs_nonneg _)
  · intro r hr x hx
    simp only [F,scaled,Pi.smul_apply,smul_eq_mul,hl _ (scaled_mem hp hr) hx,
      hl _ (scaled_mem hq hr) hx,Pi.zero_apply,mul_zero,sub_self]
    have hL : 0 ≤ L := by unfold L; positivity
    exact sub_nonpos.mpr ((sub_nonpos.mpr (mul_nonneg hM (abs_nonneg _))).trans
      (mul_nonneg hL hr.1))
  intro r hr x hx hm
  have hrc : r ∈ Icc 0 (1/2-a) := ⟨hr.1.le,hr.2⟩
  have hmax : IsLocalMax (fun y => scaled U a p r y - scaled U a q r y) x := by
    filter_upwards [hm] with y hy
    exact (sub_le_sub_iff_right (M * |p-q|)).mp ((sub_le_sub_iff_right (L*r)).mp hy)
  obtain ⟨hp2,_,d,hd,he⟩ := scaled_equation h ha hp hrc hx
  obtain ⟨hq2,hpos,e,hder,he'⟩ := scaled_equation h ha hq hrc hx
  have hs := scaled_psh h ha hp hrc
  have hf : ContinuousAt (fun y => (complexHessian (scaled U a p r) y).det.re) x :=
    Complex.continuous_re.continuousAt.comp
      (continuous_id.matrix_det.continuousAt.comp (InteriorCMA.hessian_continuous_at hp2))
  have hdet := (BTSolution.of_smooth hs).det_at_max hn hs.1.continuousOn hx hf hq2 hpos hmax
  change (complexHessian (scaled U a p r) x).det.re ≤
    (complexHessian (scaled U a q r) x).det.re at hdet
  rw [he,he'] at hdet
  have ht : HasDerivAt (fun s => L*s) L r := by
    simpa using (hasDerivAt_id' r).const_mul L
  exact ⟨_,((hd.sub hder).sub_const (M * |p-q|)).sub ht,
    sub_nonpos.mpr (scaled_rate ha hp hq hrc hb hdet)⟩

/-- The scale dependence is Lipschitz, with a bound using only the
initial amplitude, the dimension and the homogeneous lateral trace. -/
theorem scaling_bound (h : DoFlow b U) (hn : 0 < n) (hb : 0 < b)
    {M : ℝ} (ha : 0 < a) (ha' : a < 1/2) (hM : 0 ≤ M)
    (hu : ∀ x ∈ closedBall (0 : ComplexModel n) 1, |U a x| ≤ M)
    (hl : ∀ t ∈ Icc a (1/2 : ℝ), EqOn (U t) 0 (sphere (0 : ComplexModel n) 1))
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : r ∈ Icc 0 (1/2-a))
    {x : ComplexModel n} (hx : x ∈ closedBall 0 1) :
    |p * U (a + r/p) x - q * U (a + r/q) x| ≤ (M + n) * |p-q| := by
  have h₁ := scaled_compare h hn hb ha ha' hM hu hl hp hq r hr x hx
  have h₂ := scaled_compare h hn hb ha ha' hM hu hl hq hp r hr x hx
  rw [abs_sub_comm q p] at h₂
  exact abs_le.mpr ⟨by linarith only [h₂],h₁⟩

end PDEWeak.DoFlow
