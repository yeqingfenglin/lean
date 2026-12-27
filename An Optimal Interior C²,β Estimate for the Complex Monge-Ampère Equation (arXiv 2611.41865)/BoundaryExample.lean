import InteriorRough
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Why the estimate is interior

The potential ‖z‖² + Re(z₀^(19/10)) has constant determinant one on the
open unit ball centred at the first coordinate vector in ℂ². It has a
finite global C^{1,9/10} norm. Its real Hessian is unbounded as z tends to
the boundary point 0, although the full estimates hold on every inner ball.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric Set Filter TopologicalSpace PDEWeak
open scoped ENNReal ContDiff ComplexOrder Topology RealInnerProductSpace
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
noncomputable section
namespace BoundaryExample
local notation "X" => ComplexModel 2

def e : X := coordinateVector 0
def Ω : Opens X := ⟨ball e 1,isOpen_ball⟩
def v (z : X) : ℝ := (z 0 ^ ((19/10 : ℝ) : ℂ)).re
def u : X → ℝ := (fun z : X => ‖z‖^2) + v

private def proj : X →L[ℂ] ℂ := EuclideanSpace.proj 0
private def L : ℂ →L[ℝ] X →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => Complex.reCLM.comp
      (((((19/10 : ℝ) : ℂ) * a) • proj).restrictScalars ℝ)
    map_add' := by
      intro a b
      ext x
      simp [mul_add,add_mul]
    map_smul' := by
      intro r a
      ext x
      simp [Complex.real_smul]
      ring
  }

private theorem norm_e : ‖e‖ = 1 := by simp [e,coordinateVector]

private theorem in_disc {x : X} (hx : x ∈ Ω) : x 0 ∈ ball (1:ℂ) 1 := by
  rw [mem_ball,dist_eq_norm]
  have hh := (PiLp.norm_apply_le (x-e) 0).trans_lt
    (show ‖x-e‖ < 1 by rw [← dist_eq_norm]; exact hx)
  simpa [e,coordinateVector] using hh

private theorem slit {z : ℂ} (hz : z ∈ ball (1:ℂ) 1) : z ∈ Complex.slitPlane := by
  have h := (Complex.abs_re_le_norm (z-1)).trans_lt
    (show ‖z-1‖ < 1 by rw [← dist_eq_norm]; exact hz)
  simp only [Complex.sub_re,Complex.one_re] at h
  exact Or.inl (by linarith [(abs_lt.mp h).1])

private theorem smooth_v {x : X} (hx : x ∈ Ω) : ContDiffAt ℝ ∞ v x := by
  have hh : AnalyticAt ℂ (fun z : X => proj z ^ ((19/10:ℝ):ℂ)) x :=
    (proj.analyticAt x).cpow analyticAt_const (slit (in_disc hx))
  exact Complex.reCLM.contDiff.contDiffAt.comp x
    ((hh.contDiffAt (n := ∞)).restrict_scalars ℝ)

private theorem dv {x : X} (hx : x ∈ Ω) :
    fderiv ℝ v x = L (x 0 ^ ((9/10:ℝ):ℂ)) := by
  have hh := ((Complex.hasStrictDerivAt_cpow_const (c := ((19/10:ℝ):ℂ))
    (show proj x ∈ Complex.slitPlane from slit (in_disc hx))).hasDerivAt.comp_hasFDerivAt x
      proj.hasFDerivAt).restrictScalars ℝ
  rw [show ((19/10:ℝ):ℂ) - 1 = ((9/10:ℝ):ℂ) by norm_num] at hh
  exact (Complex.reCLM.hasFDerivAt.comp x hh).fderiv

private theorem ddv {x : X} (hx : x ∈ Ω) (a b : X) :
    fderiv ℝ (fderiv ℝ v) x a b =
      (((19/10:ℝ):ℂ) * (((9/10:ℝ):ℂ) * x 0 ^ ((-1/10:ℝ):ℂ) * a 0) * b 0).re := by
  have hh := ((Complex.hasStrictDerivAt_cpow_const (c := ((9/10:ℝ):ℂ))
    (show proj x ∈ Complex.slitPlane from slit (in_disc hx))).hasDerivAt.comp_hasFDerivAt x
      proj.hasFDerivAt).restrictScalars ℝ
  rw [show ((9/10:ℝ):ℂ) - 1 = ((-1/10:ℝ):ℂ) by norm_num] at hh
  have h := L.hasFDerivAt.comp x hh
  have he : fderiv ℝ v =ᶠ[𝓝 x] (fun z => L (proj z ^ ((9/10:ℝ):ℂ))) := by
    filter_upwards [Ω.isOpen.mem_nhds hx] with y hy using dv hy
  rw [he.fderiv_eq.trans h.fderiv]
  rfl

private theorem hessian_v {x : X} (hx : x ∈ Ω) : complexHessian v x = 0 := by
  ext j k : 1
  simp only [complexHessian,PshLines.realHessian_eq_fderiv,ddv hx,PiLp.smul_apply,
    smul_eq_mul,Matrix.zero_apply]
  simp [Complex.mul_re,Complex.mul_im]
  ring

private theorem twice_v {x : X} (hx : x ∈ Ω) : ContDiffAt ℝ 2 v x :=
  (smooth_v hx).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)

private theorem smooth : ContDiffOn ℝ ∞ u Ω := by
  intro x hx
  exact ((contDiff_norm_sq ℝ).contDiffAt.add (smooth_v hx)).contDiffWithinAt

private theorem hessian {x : X} (hx : x ∈ Ω) : complexHessian u x = 1 := by
  rw [u,complexHessian_add (contDiff_norm_sq ℝ).contDiffAt (twice_v hx),
    complexHessian_norm_sq,hessian_v hx,add_zero]

theorem equation : BTSolution Ω u (fun _ => 1) := by
  have ps := KEBall.BedfordTaylor.isSmoothPshOn_of_coordinateHessian (Ω := Ω)
    smooth (fun x hx => by rw [hessian hx]; exact Matrix.PosSemidef.one)
  apply (BTSolution.of_smooth ps).congr_ae
  filter_upwards [MeasureTheory.ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  simp [hessian hx]

private theorem power_holder {x y : ℂ} (hx : x ∈ ball (1:ℂ) 1) (hy : y ∈ ball (1:ℂ) 1) :
    ‖y ^ ((9/10:ℝ):ℂ) - x ^ ((9/10:ℝ):ℂ)‖ ≤ 8 * ‖y-x‖ ^ (9/10:ℝ) := by
  by_cases he : y = x
  · rw [he,sub_self,norm_zero]
    positivity
  let d := ‖y-x‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  rcases le_or_gt ‖x‖ (3*d) with hn|hn
  · have small (z : ℂ) (hz : ‖z‖ ≤ 4*d) :
        ‖z ^ ((9/10:ℝ):ℂ)‖ ≤ 4 * d ^ (9/10:ℝ) := by
      rw [Complex.norm_cpow_real]
      refine (Real.rpow_le_rpow (norm_nonneg _) hz (by norm_num : (0:ℝ) ≤ 9/10)).trans ?_
      rw [Real.mul_rpow (by norm_num) hd.le]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
    have hny : ‖y‖ ≤ 4*d := by
      have ht : ‖y‖ ≤ d+‖x‖ := by simpa [d] using norm_add_le (y-x) x
      linarith
    exact (norm_sub_le _ _).trans ((add_le_add (small y hny) (small x (by linarith))).trans_eq
      (by unfold d; ring))
  let s := ball (1:ℂ) 1 ∩ ball x (2*d)
  have hc : Convex ℝ s := (convex_ball _ _).inter (convex_ball _ _)
  have hbound (z : ℂ) (hz : z ∈ s) :
      ‖deriv (fun a : ℂ => a ^ ((9/10:ℝ):ℂ)) z‖ ≤ d ^ (-1/10:ℝ) := by
    have hz' : d ≤ ‖z‖ := by
      have h : ‖x‖ ≤ ‖z-x‖+‖z‖ := by simpa using norm_sub_le z (z-x) |>.trans_eq (add_comm _ _)
      linarith [show ‖z-x‖ < 2*d by rw [← dist_eq_norm]; exact hz.2]
    rw [Complex.deriv_cpow_const (slit hz.1),
      show ((9/10:ℝ):ℂ)-1 = ((-1/10:ℝ):ℂ) by norm_num, norm_mul,Complex.norm_real,
      Complex.norm_cpow_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (by positivity) (by norm_num)).trans
      (Real.rpow_le_rpow_of_nonpos hd hz' (by norm_num))
  have h := hc.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (Complex.hasStrictDerivAt_cpow_const (c := ((9/10:ℝ):ℂ))
      (slit hz.1)).hasDerivAt.differentiableAt) hbound
    (show x ∈ s from ⟨hx,mem_ball_self (by positivity)⟩)
    (show y ∈ s from ⟨hy,by rw [mem_ball,dist_eq_norm]; exact lt_two_mul_self hd⟩)
  have hmul : d^(-1/10:ℝ)*d = d^(9/10:ℝ) := by
    rw [← Real.rpow_add_one hd.ne']
    norm_num
  exact h.trans (hmul.le.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))

private theorem size {x : X} (hx : x ∈ Ω) : ‖x‖ ≤ 2 := by
  have h : dist x e < 1 := hx
  linarith [dist_triangle_right x 0 e, norm_e,show dist x 0 = ‖x‖ from dist_zero_right _,
    show dist (0:X) e = ‖e‖ from dist_zero_left _]

private theorem dquad (x : X) : ‖2 • innerSL ℝ x‖ ≤ 2 * ‖x‖ := by
  have h : ‖innerSL ℝ x‖ ≤ ‖x‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x)
    intro y
    exact norm_inner_le_norm x y
  rw [two_smul,two_mul]
  exact (norm_add_le _ _).trans (add_le_add h h)

private theorem du {x : X} (hx : x ∈ Ω) :
    fderiv ℝ u x = 2 • innerSL ℝ x + L (x 0 ^ ((9/10:ℝ):ℂ)) := by
  rw [u,fderiv_add (contDiff_norm_sq ℝ |>.contDiffAt.differentiableAt one_ne_zero)
    ((twice_v hx).differentiableAt (by norm_num)),fderiv_norm_sq_apply,dv hx]

private theorem bound_u {x : X} (hx : x ∈ Ω) : ‖u x‖ ≤ 4 + (2:ℝ)^(19/10:ℝ) := by
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖x‖)]
    nlinarith [size hx,norm_nonneg x]
  · rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (by
      rw [Complex.norm_cpow_real]
      exact Real.rpow_le_rpow (norm_nonneg _) ((PiLp.norm_apply_le x 0).trans (size hx))
        (by norm_num))

private theorem bound_du {x : X} (hx : x ∈ Ω) :
    ‖fderiv ℝ u x‖ ≤ 4 + ‖L‖ * (2:ℝ)^(9/10:ℝ) := by
  rw [du hx]
  refine (norm_add_le _ _).trans (add_le_add ((dquad x).trans (by linarith [size hx]))
    ((L.le_opNorm _).trans ?_))
  rw [Complex.norm_cpow_real]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) ((PiLp.norm_apply_le x 0).trans (size hx))
      (by norm_num)) (norm_nonneg _)

private theorem holder_du {x y : X} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ‖fderiv ℝ u y - fderiv ℝ u x‖ ≤ (4+‖L‖*8) * dist y x ^ (9/10:ℝ) := by
  rw [du hy,du hx,add_sub_add_comm,← smul_sub,← map_sub,← map_sub,add_mul,dist_eq_norm]
  refine (norm_add_le _ _).trans (add_le_add ((dquad _).trans ?_) ((L.le_opNorm _).trans ?_))
  · have hd : ‖y-x‖ ≤ 2 := by
      rw [← dist_eq_norm]
      linarith [dist_triangle_right y x e,show dist y e < 1 from hy,show dist x e < 1 from hx]
    have hd' : 0 ≤ ‖y-x‖ := norm_nonneg _
    rcases le_total ‖y-x‖ 1 with h|h
    · have hh : ‖y-x‖ ≤ ‖y-x‖ ^ (9/10:ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
          hd' h (by norm_num) (show (9/10:ℝ) ≤ 1 by norm_num)
      linarith
    · linarith [Real.one_le_rpow h (show (0:ℝ) ≤ 9/10 by norm_num)]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((power_holder (in_disc hx) (in_disc hy)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
      (PiLp.norm_apply_le (y-x) 0) (by norm_num)) (by norm_num))) (norm_nonneg _)

theorem finite_input :
    ∃ U : ℝ, 0 < U ∧ c1HolderNorm u Ω (9/10) ≤ ENNReal.ofReal U := by
  let A := 4+(2:ℝ)^(19/10:ℝ)
  let B := 4+‖L‖*(2:ℝ)^(9/10:ℝ)
  let K := 4+‖L‖*8
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have hk : 0 < K := by unfold K; positivity
  refine ⟨A+B+K,by positivity,?_⟩
  rw [ENNReal.ofReal_add (by positivity) hk.le,ENNReal.ofReal_add ha hb]
  exact add_le_add (add_le_add ((supNormOn_le_iff ha).mpr fun _ hx => bound_u hx)
    ((supNormOn_le_iff hb).mpr fun _ hx => bound_du hx))
    ((holderSeminormOn_le_iff (by norm_num) hk.le).mpr fun _ hx _ hy => holder_du hx hy)

private theorem on_axis {t : ℝ} (ht : 0 < t) (ht' : t < 1) : t • e ∈ Ω := by
  change t • e ∈ ball e 1
  rw [mem_ball,dist_eq_norm,show t • e - e = (t-1) • e by rw [sub_smul,one_smul],
    norm_smul,norm_e,Real.norm_eq_abs]
  rw [mul_one,abs_lt]
  constructor <;> linarith

/-- Along the first real coordinate direction the singular part of the
second derivative is (171/100)t^(-1/10), with constant determinant one. -/
theorem second_derivative {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    fderiv ℝ (fderiv ℝ u) (t • e) e e = 2 + 171/100 * t ^ (-1/10:ℝ) := by
  rw [← PshLines.realHessian_eq_fderiv,u,PshLines.realHessian_add
    (contDiff_norm_sq ℝ).contDiffAt (twice_v (on_axis ht ht')),
    PshLines.realHessian_norm_sq,real_inner_self_eq_norm_sq,norm_e,
    PshLines.realHessian_eq_fderiv,ddv (on_axis ht ht')]
  have he : e 0 = 1 := by simp [e,coordinateVector]
  have hh : (t • e) 0 = (t:ℂ) := by simp [he,Complex.real_smul]
  rw [hh,he,← Complex.ofReal_cpow ht.le]
  simp only [mul_one,one_pow,← Complex.ofReal_mul,Complex.ofReal_re]
  ring

theorem unbounded_hessian (C : ℝ) : ∃ z ∈ Ω, C < ‖fderiv ℝ (fderiv ℝ u) z‖ := by
  obtain ⟨t,ht,ht',hl⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (zero_lt_one' ℝ))).and
      ((tendsto_rpow_neg_nhdsGT_zero (show (-1/10:ℝ) < 0 by norm_num)).eventually
        (eventually_gt_atTop C)))).exists
  change 0 < t at ht
  change t < 1 at ht'
  change C < t ^ (-1/10:ℝ) at hl
  refine ⟨_,on_axis ht ht',?_⟩
  have h := (fderiv ℝ (fderiv ℝ u) (t • e)).le_opNorm₂ e e
  rw [second_derivative ht ht',norm_e,mul_one,mul_one,Real.norm_eq_abs] at h
  exact lt_of_lt_of_le (by
    linarith [show 0 < t ^ (-1/10:ℝ) by positivity]) ((le_abs_self _).trans h)

theorem no_global_bound : c2HolderNorm u Ω (1/2) = ⊤ := by
  by_contra hn
  let C := (c2HolderNorm u Ω (1/2)).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hb : c2HolderNorm u Ω (1/2) ≤ ENNReal.ofReal C := (ENNReal.ofReal_toReal hn).symm.le
  have h : supNormOn (fderiv ℝ (fderiv ℝ u)) Ω ≤ ENNReal.ofReal C :=
    (le_add_right (le_add_left le_rfl)).trans hb
  obtain ⟨x,hx,hx'⟩ := unbounded_hessian C
  exact (not_lt.mpr ((supNormOn_le_iff hC).mp h x hx)) hx'

/-- The same example obeys the theorem with a bound on each interior
subset and admits no finite bound on the entire connected domain. -/
theorem interior_only :
    IsConnected (Ω : Set X) ∧
    BTSolution Ω u (fun _ => 1) ∧ ContDiffOn ℝ 1 u Ω ∧
    (∃ U : ℝ, 0 < U ∧ c1HolderNorm u Ω (9/10) ≤ ENNReal.ofReal U) ∧
    c0HolderNorm (fun _ : X => (1:ℝ)) Ω (1/2) ≤ ENNReal.ofReal 1 ∧
    (∀ s : Set X, IsCompact (closure s) → closure s ⊆ Ω →
      ∃ C : ℝ, 0 < C ∧ c2HolderNorm u s (1/2) ≤ ENNReal.ofReal C) ∧
    c2HolderNorm u Ω (1/2) = ⊤ := by
  have h1 := smooth.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1)
  have hb : supNormOn (fun _ : X => (1:ℝ)) Ω ≤ ENNReal.ofReal 1 :=
    (supNormOn_le_iff zero_le_one).mpr (fun _ _ => by simp)
  have he : holderSeminormOn (fun _ : X => (1:ℝ)) Ω (1/2) ≤ ENNReal.ofReal 0 :=
    (holderSeminormOn_le_iff (by norm_num) le_rfl).mpr (fun _ _ _ _ => by simp)
  have hf : c0HolderNorm (fun _ : X => (1:ℝ)) Ω (1/2) ≤ ENNReal.ofReal 1 := by
    simpa only [c0HolderNorm,ENNReal.ofReal_zero,add_zero] using add_le_add hb he
  refine ⟨isConnected_ball one_pos,equation,h1,
    finite_input,hf,?_,no_global_bound⟩
  intro s hc hs
  obtain ⟨U,hU,hu⟩ := finite_input
  obtain ⟨C,hC,h⟩ := li_li_zhang_on_compact (α := 1/2) (β := 9/10) (M := 1) (m := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hU.le zero_le_one
    one_pos Ω s hc hs
  exact ⟨C,hC,(h u _ equation.equation h1 hu hf (fun _ _ => le_rfl)).2⟩

end BoundaryExample

#print axioms BoundaryExample.second_derivative
#print axioms BoundaryExample.no_global_bound
#print axioms BoundaryExample.interior_only
#check BoundaryExample.interior_only
