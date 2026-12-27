import PDEWeak.LLZPrepareSecond
import PDEWeak.LLZPrepareQuadratic
import PDEWeak.LLZTraceMaximum

/-!
# Preparing the normalized comparison potential

Two Green averages preserve a common lower bound for the determinant
root. A quadratic correction restores its value at the centre. All the
constants are chosen before the scale, the potential and the density.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Metric Set InteriorCMA
open scoped ComplexOrder
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
noncomputable section
namespace PDEWeak
open LLZPrepare

variable {n : ℕ}
local notation "X" => ComplexModel n

private theorem root_oscillation (hn : 0 < n) {m β L : ℝ}
    (hm : 0 < m) (hβ : 0 < β) (hL : 0 ≤ L) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ r : ℝ, 0 < r → ∀ f : X → ℝ,
      (∀ x ∈ ball 0 2, m ≤ f x) →
      (∀ x ∈ ball 0 2, ∀ y ∈ ball 0 2, |f x - f y| ≤ L*r^β * dist y x ^ β) →
      ∀ x ∈ ball 0 2, |root f 0 - root f x| < A*r^β := by
  obtain ⟨R,hR,h⟩ := root_holder_bound hn hm
  refine ⟨R*L*2^β+1,le_add_of_nonneg_left (by positivity),?_⟩
  intro r hr f hf hh x hx
  have h0 : (0:X) ∈ ball (0:X) 2 := mem_ball_self (by norm_num)
  calc
    _ ≤ R * |f 0 - f x| := h _ _ (hf _ h0) (hf _ hx)
    _ ≤ R * (L*r^β * 2^β) :=
      mul_le_mul_of_nonneg_left ((hh _ h0 _ hx).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (mem_ball.mp hx).le hβ.le) (by positivity))) hR.le
    _ < _ := by linarith only [show 0 < r^β by positivity]

private theorem size_bound {a b c A B U D σ β r : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : 0 ≤ U) (hD : 0 ≤ D)
    (hσ : σ ≤ 1/4) (hβ : 0 < β) (hr : 0 < r) (hr1 : r ≤ 1)
    (ha : a ≤ U/r^2 + (A+(U+D))*r^β) (hb : b ≤ U/r^2 + A*r^β*2)
    (hc : c ≤ B*r^(-3*σ)) :
    a+b+c ≤ (2*U+(A+(U+D))+2*A+B)*r^(-10:ℝ) := by
  have hu : U/r^2 ≤ U*r^(-10:ℝ) := by
    rw [div_eq_mul_inv,← Real.rpow_two,← Real.rpow_neg hr.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1
      (by norm_num)) hU
  have h1 := Real.rpow_le_rpow_of_exponent_ge hr hr1 (show (-10:ℝ) ≤ β by linarith)
  have h2 := Real.rpow_le_rpow_of_exponent_ge hr hr1 (show (-10:ℝ) ≤ -3*σ by linarith)
  linarith only [ha,hb,hc,hu,mul_le_mul_of_nonneg_left h1 (show 0 ≤ A+(U+D) by positivity),
    mul_le_mul_of_nonneg_left h1 hA,mul_le_mul_of_nonneg_left h2 hB]

/-- A strictly plurisubharmonic reference with the frozen determinant
as a lower bound, controlled trace and polynomial C²,¹ norm. -/
theorem llz_prepare (hn : 2 ≤ n) {m β M L D U σ : ℝ}
    (hm : 0 < m) (hb : 0 < β) (hb1 : β < 1) (_hM : 0 < M) (hL : 0 ≤ L)
    (hD : 0 < D) (hU : 0 ≤ U) (hσ : 0 < σ) (hσ1 : σ ≤ 1/4) :
    ∃ C ρ : ℝ, 1 ≤ C ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ∀ r : ℝ, 0 < r → r ≤ ρ →
    ∀ u f : X → ℝ, BTSolution (interiorBall 0) u f →
    GradientBound u (ball 0 2) (1-σ) (D*r^(-σ)) →
    (∀ x ∈ ball 0 2, |u x| + ‖fderiv ℝ u x‖ ≤ U/r^2) →
    (∀ x ∈ ball 0 2, m ≤ f x ∧ f x ≤ M) →
    (∀ x ∈ ball 0 2, ∀ y ∈ ball 0 2, |f x - f y| ≤ L*r^β * dist y x ^ β) →
    (∀ x ∈ ball 0 1, f x < ((f 0)^(n:ℝ)⁻¹ + C*r^β)^n) ∧
    ∃ v : X → ℝ, (∀ x ∈ closedBall 0 1, ContDiffAt ℝ 2 v x) ∧
      (∀ x ∈ closedBall 0 1, (complexHessian v x).PosDef) ∧
      (∀ x ∈ closedBall 0 1, f 0 ≤ (complexHessian v x).det.re) ∧
      (∀ x ∈ closedBall 0 1, |v x - u x| ≤ C*r^β) ∧
      (∀ x ∈ closedBall 0 1, (complexHessian v x).trace.re ≤ C*r^(-3*σ)) ∧
      (∀ x ∈ closedBall 0 1, |v x| + ‖fderiv ℝ v x‖ + ‖fderiv ℝ (fderiv ℝ v) x‖ ≤
        C*r^(-10:ℝ)) ∧
      ∀ x ∈ closedBall 0 1, ∀ y ∈ closedBall 0 1,
        ‖fderiv ℝ (fderiv ℝ v) y - fderiv ℝ (fderiv ℝ v) x‖ ≤ C*r^(-10:ℝ) * dist y x := by
  have hn' : 0 < n := by omega
  obtain ⟨A,hA,hroot⟩ := root_oscillation hn' hm hb hL
  have hA' := zero_lt_one.trans_le hA
  let B := hessBound n D + 2*A
  have hB : 0 ≤ B := by unfold B hessBound; positivity
  let C := max (A+(U+D)) (max ((n:ℝ)*B)
    (max (2*U+(A+(U+D))+2*A+B) (lipBound n D)))
  have heC : A+(U+D) ≤ C := le_max_left _ _
  have hAC : A ≤ C := (le_add_of_nonneg_right (by positivity)).trans heC
  have htC : (n:ℝ)*B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hsC : 2*U+(A+(U+D))+2*A+B ≤ C :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hlC : lipBound n D ≤ C :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨C,1/4,hA.trans hAC,by norm_num,by norm_num,?_⟩
  intro r hr hr1 u f hs hg hu hf hh
  have hr' : r ≤ 1 := by linarith
  let a := A*r^β
  have ha : 0 < a := by unfold a; positivity
  have hosc := hroot r hr f (fun z hz => (hf _ hz).1) hh
  have hnonneg (z) (hz : z ∈ ball (0:X) 2) : 0 ≤ root f z :=
    Real.rpow_nonneg (hm.le.trans (hf _ hz).1) _
  have hpow (z) (hz : z ∈ ball (0:X) 2) : root f z ^ n = f z :=
    Real.rpow_inv_natCast_pow (hm.le.trans (hf _ hz).1) hn'.ne'
  constructor
  · intro x hx
    have hi : x ∈ ball (0:X) 2 := ball_subset_ball (by norm_num) hx
    have hlt : root f x < root f 0 + C*r^β := by
      linarith only [(abs_lt.mp (hosc x hi)).1,
        mul_le_mul_of_nonneg_right hAC (show 0 ≤ r^β by positivity)]
    exact (hpow x hi).symm.trans_lt (pow_lt_pow_left₀ hlt (hnonneg _ hi) hn'.ne')
  let d := max 0 (root f 0 - a)
  have hd : 0 ≤ d := le_max_left _ _
  have hdf (z) (hz : z ∈ ball (0:X) 2) : d ≤ root f z := by
    refine max_le (hnonneg z hz) ?_
    unfold a
    linarith only [(abs_lt.mp (hosc z hz)).2]
  have hv (z) (hz : z ∈ ball (0:X) 2) : ‖fderiv ℝ u z‖ ≤ U/r^2 :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (hu z hz)
  obtain ⟨w,hw,hw'⟩ := twice hn' hb hb1 hD hU hσ hσ1 hr hr1 hs hg hv hh hd hdf
  let v := corrected a w
  have hdet (x) (hx : x ∈ closedBall (0:X) 1) :=
    corrected_det hn' hw (hw' x hx).1 hd (hw' x hx).2.1 ha
  have herr (x) (hx : x ∈ closedBall (0:X) 1) :
      |v x - u x| ≤ (A+(U+D))*r^β := by
    rw [add_mul]
    exact (abs_sub_le _ (w x) _).trans
      (add_le_add (corrected_error w ha.le hx) (hw' x hx).2.2.1)
  have hhess (x) (hx : x ∈ closedBall (0:X) 1) :
      ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ B*r^(-3*σ) := by
    apply (corrected_hess hw ha.le x).trans
    unfold B a
    rw [add_mul,mul_comm (A*r^β),← mul_assoc]
    exact add_le_add (hw' x hx).2.2.2.2.1 (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hr hr' (by linarith)) (by positivity))
  refine ⟨v,fun _ _ => (corrected_smooth hw a).contDiffAt,fun x hx => (hdet x hx).1,
    ?_, fun x hx => (herr x hx).trans (mul_le_mul_of_nonneg_right heC (by positivity)),?_,?_,?_⟩
  · intro x hx
    have h0 : (0:X) ∈ ball (0:X) 2 := mem_ball_self (by norm_num)
    have hd0 : root f 0 ≤ d+a := sub_le_iff_le_add.mp (le_max_right _ _)
    exact (hpow 0 h0).symm.le.trans
      ((pow_le_pow_left₀ (hnonneg 0 h0) hd0 n).trans (hdet x hx).2)
  · intro x hx
    apply (Trace.trace_real_bound v x).trans
    apply (mul_le_mul_of_nonneg_left (hhess x hx) (by positivity : 0 ≤ (n:ℝ))).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right htC (by positivity)
  · intro x hx
    have hi : x ∈ ball (0:X) 2 := closedBall_subset_ball (by norm_num) hx
    have hux : |u x| ≤ U/r^2 := (le_add_of_nonneg_right (norm_nonneg _)).trans (hu _ hi)
    have hval : |v x| ≤ U/r^2 + (A+(U+D))*r^β := by
      rw [← Real.norm_eq_abs, add_comm]
      exact (norm_le_norm_sub_add (v x) (u x)).trans (add_le_add (herr _ hx) hux)
    have hgr := (corrected_grad hw ha.le hx).trans
      (add_le_add (hw' x hx).2.2.2.1 le_rfl)
    exact (size_bound hA'.le hB hU hD.le hσ1 hb hr hr' hval hgr (hhess x hx)).trans
      (mul_le_mul_of_nonneg_right hsC (by positivity))
  intro x hx y hy
  unfold v
  rw [corrected_lip hw]
  exact ((hw' x hx).2.2.2.2.2 y hy).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlC (by positivity)) dist_nonneg)

end PDEWeak
