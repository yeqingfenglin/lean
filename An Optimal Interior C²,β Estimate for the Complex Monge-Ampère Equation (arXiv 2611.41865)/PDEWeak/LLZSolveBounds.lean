import KEBall.DirichletPrescribedDensitySolvable
import KEBall.DirichletCompactness
import KEBall.MoserTrudingerSmoothGibbsExtension

/-!
# Polynomial bounds for the smooth prescribed-density solve

The boundary estimate uses the gradient of the log density and the
interior estimate uses its directional second derivative from below.
We retain their dependence on the density range and collect all
positive powers of the dilation into one polynomial bound.
-/
set_option autoImplicit false
set_option maxHeartbeats 1150000
open Metric Set KEBall
open scoped ComplexOrder ContDiff
noncomputable section
namespace PDEWeak.LLZ

private def Growth (f : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 1 ≤ x → 0 ≤ f x) ∧
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ x : ℝ, 1 ≤ x → f x ≤ C*x^N

namespace Growth
variable {f g : ℝ → ℝ}

private theorem const {a : ℝ} (ha : 0 < a) : Growth fun _ => a :=
  ⟨fun _ _ => ha.le,a,ha,0,fun x _ => by simp⟩

private theorem var : Growth fun x => x :=
  ⟨fun _ hx => zero_le_one.trans hx,1,one_pos,1,fun _ _ => by simp⟩

private theorem add (hf : Growth f) (hg : Growth g) : Growth fun x => f x+g x := by
  obtain ⟨h0,A,hA,i,ha⟩ := hf
  obtain ⟨h1,B,hB,j,hb⟩ := hg
  refine ⟨fun x hx => add_nonneg (h0 x hx) (h1 x hx),A+B,by positivity,max i j,?_⟩
  intro x hx
  rw [add_mul]
  exact add_le_add ((ha x hx).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (le_max_left _ _)) hA.le))
    ((hb x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_right _ _)) hB.le))

private theorem mul (hf : Growth f) (hg : Growth g) : Growth fun x => f x*g x := by
  obtain ⟨h0,A,hA,i,ha⟩ := hf
  obtain ⟨h1,B,hB,j,hb⟩ := hg
  refine ⟨fun x hx => mul_nonneg (h0 x hx) (h1 x hx),A*B,by positivity,i+j,?_⟩
  intro x hx
  have h := mul_le_mul (ha x hx) (hb x hx) (h1 x hx) ((h0 x hx).trans (ha x hx))
  rw [pow_add,mul_mul_mul_comm A B]
  exact h

private theorem div (hf : Growth f) {a : ℝ} (ha : 0 < a) : Growth fun x => f x/a := by
  simp only [div_eq_mul_inv]
  exact hf.mul (const (inv_pos.mpr ha))

private theorem pow (hf : Growth f) (n : ℕ) : Growth fun x => f x^n := by
  induction n with
  | zero => simp only [pow_zero]; exact const one_pos
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

end Growth

private def hessianBound (n : ℕ) (a A T : ℝ) : ℝ :=
  2 * (2*T) + 4*(2*T)*((3*(A*T^2)+1)/n) +
    (2*(2*T)+4*((2*T)^n/a^(n-1)+((2*T)*((3*(A*T^2)+1)/n))^2/(4*a))) +
    ((A*T^3+1)/n)*(2*T)

private theorem hessian_growth {n : ℕ} (hn : 0 < n) {a A : ℝ}
    (ha : 0 < a) (hA : 0 < A) : Growth (hessianBound n a A) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := Growth.const (show (0:ℝ) < 1 by norm_num)
  have h2 := Growth.const (show (0:ℝ) < 2 by norm_num)
  have h3 := Growth.const (show (0:ℝ) < 3 by norm_num)
  have h4 := Growth.const (show (0:ℝ) < 4 by norm_num)
  have ht := Growth.var
  have hb := h2.mul ht
  have hk := (Growth.const hA).mul (ht.pow 2)
  have hm := (Growth.const hA).mul (ht.pow 3)
  have hd := ((h3.mul hk).add h1).div hn'
  exact (((h2.mul hb).add ((h4.mul hb).mul hd)).add
    ((h2.mul hb).add (h4.mul (((hb.pow n).div (pow_pos ha (n-1))).add
      (((hb.mul hd).pow 2).div (show 0 < 4*a by positivity)))))).add
    (((hm.add h1).div hn').mul hb)

theorem smooth_solve {n : ℕ} (hn : 2 ≤ n) {m A : ℝ} (hm : 0 < m) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ T : ℝ, 1 ≤ T → ∀ p : E n → ℝ,
      ContDiff ℝ ∞ p →
      (∀ x ∈ unitBall n, m ≤ Real.exp (p x) ∧ Real.exp (p x) ≤ 2*T) →
      (∀ x, ‖fderiv ℝ p x‖ ≤ A*T^2) →
      (∀ x, ‖realHessian p x‖ ≤ A*T^3) →
      ∃ w : E n → ℝ, ContDiff ℝ ∞ w ∧ (∀ x ∈ unitSphere n, w x = 0) ∧
        (∀ x ∈ unitBall n, (complexHessian w x).PosDef) ∧
        (∀ x ∈ unitBall n, (complexHessian w x).det.re = Real.exp (p x)) ∧
        ∀ x ∈ closedUnitBall n, ‖realHessian w x‖ ≤ C*T^N := by
  have hn0 : 0 < n := by omega
  let a := m ^ (n:ℝ)⁻¹
  have ha : 0 < a := Real.rpow_pos_of_pos hm _
  obtain ⟨C,hC,N,hN⟩ := (hessian_growth hn0 ha hA).2
  refine ⟨C,hC,N,?_⟩
  intro T hT p hp hd hgrad hhess
  have ht : 0 < T := one_pos.trans_le hT
  let f := fun x => Real.exp (p x)
  obtain ⟨q,hs,hz,hpos,he⟩ := exists_smoothNear_dirichlet_prescribed_density hn hp.exp
    (fun _ _ => Real.exp_pos _)
  obtain ⟨w,hw,hwq⟩ := MoserTrudinger.exists_global_contDiff_of_smoothNear hs
  have hH (x : E n) (hx : x ∈ unitBall n) : complexHessian w x = complexHessian q x :=
    complexHessian_congr_of_eventuallyEq (hwq x (ball_subset_closedBall hx))
  have hzero (x : E n) (hx : x ∈ unitSphere n) : w x = 0 :=
    (hwq x (sphere_subset_closedBall hx)).self_of_nhds.trans (hz x hx)
  have hwpos (x : E n) (hx : x ∈ unitBall n) : (complexHessian w x).PosDef := by
    rw [hH x hx]
    exact hpos x hx
  have heq (x : E n) (hx : x ∈ unitBall n) : (complexHessian w x).det.re = f x := by
    rw [hH x hx]
    exact he x hx
  refine ⟨w,hw,hzero,hwpos,heq,?_⟩
  have hw' : SmoothNear (closedUnitBall n) w :=
    ⟨univ,isOpen_univ,subset_univ _,hw.contDiffOn⟩
  have hf : SmoothNear (closedUnitBall n) f :=
    ⟨univ,isOpen_univ,subset_univ _,hp.exp.contDiffOn⟩
  have hb : 0 < 2*T := by positivity
  have hden (x : E n) (hx : x ∈ unitBall n) : a^n ≤ f x ∧ f x ≤ (2*T)^n := by
    rw [show a^n = m from Real.rpow_inv_natCast_pow hm.le hn0.ne']
    exact ⟨(hd x hx).1,(hd x hx).2.trans
      (le_self_pow₀ (by linarith : 1 ≤ 2*T) hn0.ne')⟩
  have hlog : (fun x => Real.log (f x)) = p := funext fun x => Real.log_exp _
  have hlog1 (x : E n) (_ : x ∈ unitBall n) :
      ‖fderiv ℝ (fun y => Real.log (f y)) x‖ ≤ A*T^2 := by rw [hlog]; exact hgrad x
  have hlog2 (x : E n) (_ : x ∈ unitBall n) (v : E n) (hv : ‖v‖ = 1) :
      -(A*T^3) ≤ realHessian (fun y => Real.log (f y)) x v v := by
    rw [hlog]
    have ht' := ((realHessian p x v).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((realHessian p x).le_opNorm v) (norm_nonneg v))
    rw [hv,mul_one,mul_one,Real.norm_eq_abs] at ht'
    exact (abs_le.mp (ht'.trans (hhess x))).1
  have hbd (x : E n) (hx : x ∈ unitSphere n) (v : E n) (hv : ‖v‖ = 1) :=
    abs_realHessian_self_le_on_sphere_of_dirichlet_det hn0 hw' hf hzero hwpos heq
      ha hb (show 0 ≤ A*T^2 by positivity) hden hlog1 hx hv
  have hfull := abs_realHessian_self_le_of_dirichlet_det hn0 hw' hf hzero hwpos heq
    ha hb (show 0 ≤ A*T^3 by positivity) hden hbd hlog2
  intro x hx
  exact norm_realHessian_le_of_unit_test hw.contDiffAt (by positivity)
    (fun v hv => (hfull x hx v hv).trans (hN T hT))

end PDEWeak.LLZ
