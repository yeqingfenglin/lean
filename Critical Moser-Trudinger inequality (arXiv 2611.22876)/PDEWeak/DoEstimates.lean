import PDEWeak.DoConstruction
import PDEWeak.DoTime
import PDEWeak.DoQuadratic

/-!
# Uniform estimates after the lateral correction has vanished

The two-sided time estimate bounds the determinant independently of
the initial derivatives. Quadratic barriers then control the spatial
boundary gradient and give a strictly positive normal derivative.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000

open Filter Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff NNReal Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian IsLocallyBoundedPshOn)
noncomputable section
namespace PDEWeak

variable {n : ℕ} {v : ComplexModel n → ℝ} {b : ℝ}

/-- Bounds on a delayed cylinder, without an interior spatial gradient
or a trace bound. The same constants work for the entire tail. -/
structure DoControl (U : ℝ → ComplexModel n → ℝ) (a M m A : ℝ) : Prop where
  amplitude : ∀ t ∈ Icc a (1/2 : ℝ), ∀ x ∈ closedBall (0 : ComplexModel n) 1, |U t x| ≤ M
  time : ∀ t ∈ Icc a (1/2 : ℝ), ∀ x ∈ ball (0 : ComplexModel n) 1,
    |deriv (fun s => U s x) t| ≤ M
  determinant : ∀ t ∈ Icc a (1/2 : ℝ), ∀ x ∈ ball (0 : ComplexModel n) 1,
    m^n < (complexHessian (U t) x).det.re ∧ (complexHessian (U t) x).det.re < A^n
  quadratic : ∀ t ∈ Icc a (1/2 : ℝ), ∀ x ∈ closedBall (0 : ComplexModel n) 1,
    A*(‖x‖^2-1) ≤ U t x ∧ U t x ≤ m*(‖x‖^2-1)
  gradient : ∀ t ∈ Icc a (1/2 : ℝ), ∀ x ∈ sphere (0 : ComplexModel n) 1,
    ‖fderivWithin ℝ (U t) (closedBall (0 : ComplexModel n) 1) x‖ ≤ 2*A
  normal : ∀ t ∈ Icc a (1/2 : ℝ), ∀ x ∈ sphere (0 : ComplexModel n) 1,
    fderivWithin ℝ (U t) (closedBall (0 : ComplexModel n) 1) x x ∈ Icc (2*m) (2*A)

theorem DoApproximation.control {U : ℕ → ℝ → ComplexModel n → ℝ} {V : ℝ → ComplexModel n → ℝ}
    (h : DoApproximation b v U V) (hn : 0 < n) (hb : 0 < b)
    {a : ℝ} (ha : a ∈ Ioo 0 (1/2 : ℝ)) :
    ∃ M m A : ℝ, 0 < M ∧ 0 < m ∧ 0 < A ∧ ∀ᶠ j in atTop, DoControl (U j) a M m A := by
  obtain ⟨R,hR,hbound⟩ := h.bounded
  have hδ := half_pos ha.1
  have hδ' : a/2 < 1/2 := (half_lt_self ha.1).trans ha.2
  let L := (2*R+(n:ℝ))/(a/2)
  let lo := (1/2 : ℝ)^n * b * Real.exp (-L)
  let hi := b * Real.exp L
  have hlo : 0 < lo := by unfold lo; positivity
  have hhi : 0 < hi := by unfold hi; positivity
  let m := min 1 (lo/2)
  let A := hi+1
  have hm : 0 < m := lt_min one_pos (half_pos hlo)
  have hA : 0 < A := by unfold A; positivity
  have hmn : m^n < lo := (pow_le_of_le_one hm.le (min_le_left _ _) hn.ne').trans_lt
    ((min_le_right _ _).trans_lt (half_lt_self hlo))
  have hAn : hi < A^n := (lt_add_one hi).trans_le
    (le_self_pow₀ (by linarith) hn.ne')
  refine ⟨max R L,m,A,hR.trans_le (le_max_left _ _),hm,hA,?_⟩
  filter_upwards [hbound,h.lateral (a/2) hδ] with j hj hlat
  have hu : ∀ t ∈ Icc (a/2) (1/2 : ℝ), ∀ x ∈ closedBall (0 : ComplexModel n) 1,
      |U j t x| ≤ R := fun t ht => hj t ⟨hδ.le.trans ht.1,ht.2⟩
  have hd (t : ℝ) (ht : t ∈ Icc a (1/2 : ℝ)) (x : ComplexModel n) (hx : x ∈ ball 0 1) :
      m^n < (complexHessian (U j t) x).det.re ∧ (complexHessian (U j t) x).det.re < A^n := by
    have hh := (h.flow j).determinant_bounds hn hb hδ hδ' hR.le hu hlat hδ (t := t)
      ⟨by linarith [ht.1],ht.2⟩ hx
    exact ⟨hmn.trans_le hh.1,hh.2.trans_lt hAn⟩
  have hs (t : ℝ) (ht : t ∈ Icc a (1/2 : ℝ)) :=
    (h.flow j).smooth t ⟨ha.1.trans_le ht.1,ht.2⟩
  have hq (t : ℝ) (ht : t ∈ Icc a (1/2 : ℝ)) :=
    do_quadratic_bounds hn (hs t ht) (hlat t ⟨(half_lt_self ha.1).le.trans ht.1,ht.2⟩)
      (fun x hx => ((h.flow j).equation t ⟨ha.1.trans_le ht.1,ht.2⟩ x hx).1) hm hA (hd t ht)
  refine ⟨fun t ht x hx => (hj t ⟨ha.1.le.trans ht.1,ht.2⟩ x hx).trans (le_max_left _ _),
    ?_,hd,hq,fun t ht => do_boundary_gradient (hs t ht) hm hA (hq t ht),
    fun t ht x hx => do_normal_bounds (hs t ht) (hq t ht) x hx⟩
  intro t ht x hx
  apply le_trans _ (le_max_right R L)
  unfold L
  rw [le_div_iff₀' hδ]
  exact (mul_le_mul_of_nonneg_right (by linarith [ht.1] : a/2 ≤ t-a/2) (abs_nonneg _)).trans
    ((h.flow j).time_bound hn hb hδ hδ' hR.le hu hlat t
      ⟨(half_lt_self ha.1).trans_le ht.1,ht.2⟩ x hx)

variable {U : ℝ → ComplexModel n → ℝ} {a M m A : ℝ}

theorem DoControl.nonpos (h : DoControl U a M m A) (hm : 0 < m)
    {t : ℝ} (ht : t ∈ Icc a (1/2 : ℝ)) {x : ComplexModel n} (hx : x ∈ closedBall 0 1) :
    U t x ≤ 0 := by
  apply (h.quadratic t ht x hx).2.trans
  exact mul_nonpos_of_nonneg_of_nonpos hm.le
    (by nlinarith [norm_nonneg x,mem_closedBall_zero_iff.mp hx])

theorem DoControl.weight (h : DoControl U a M m A)
    {t : ℝ} (ht : t ∈ Icc a (1/2 : ℝ)) {x : ComplexModel n} (hx : x ∈ closedBall 0 1) :
    1 ≤ M^2+2 - ‖x‖^2 - (U t x)^2 := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg x) (mem_closedBall_zero_iff.mp hx) 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (h.amplitude t ht x hx) 2
  rw [sq_abs] at h₂
  linarith

end PDEWeak
