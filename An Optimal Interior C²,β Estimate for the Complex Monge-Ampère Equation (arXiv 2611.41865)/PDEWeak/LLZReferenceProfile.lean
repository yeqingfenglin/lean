import PDEWeak.Charts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A convex correction to obtain constant boundary data

Normalize the C² norm of the input by one. The quadratic q is below
the normalized input on the inner ball and dominates it on the unit
sphere. Apply a smooth positive part to the difference. Since the
difference has positive real Hessian, the correction is plurisubharmonic.

The smooth transition construction and the directional chain rule adapt
KEBall.BedfordTaylorSmoothMax (Apache License 2.0) to C² input functions.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Metric Set Filter InteriorCMA PshLines
open PshLines.FirstPass (ComplexModel complexHessian_dotProduct_mulVec_eq_leviForm)
open PshLines.FirstPass.MongeAmpere
open scoped Topology ContDiff RealInnerProductSpace ComplexOrder
noncomputable section
namespace PDEWeak.LLZReference

/-- A convex smooth positive part, affine to the right of one. -/
def ρ (s : ℝ) : ℝ := ∫ t in 0..s, Real.smoothTransition t

theorem dρ : deriv ρ = Real.smoothTransition :=
  funext fun s => (Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt.deriv

theorem ρ_smooth : ContDiff ℝ ∞ ρ := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun s =>
    (Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt.differentiableAt, ?_⟩
  rw [dρ]
  exact Real.smoothTransition.contDiff

theorem ρ_zero {s : ℝ} (hs : s ≤ 0) : ρ s = 0 := by
  unfold ρ
  rw [show (∫ t in (0:ℝ)..s, Real.smoothTransition t) = ∫ _ in (0:ℝ)..s, (0:ℝ) from
    intervalIntegral.integral_congr (by
      intro t ht
      rw [uIcc_of_ge hs] at ht
      exact Real.smoothTransition.zero_of_nonpos ht.2)]
  simp

theorem ρ_affine {s : ℝ} (hs : 1 ≤ s) : ρ s = ρ 1 + (s - 1) := by
  have h : (∫ t in (1:ℝ)..s, Real.smoothTransition t) = s - 1 := by
    rw [show (∫ t in (1:ℝ)..s, Real.smoothTransition t) = ∫ _ in (1:ℝ)..s, (1:ℝ) from
      intervalIntegral.integral_congr (by
        intro t ht
        rw [uIcc_of_le hs] at ht
        exact Real.smoothTransition.one_of_one_le ht.1)]
    simp
  unfold ρ
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (Real.smoothTransition.continuous.intervalIntegrable 0 1)
    (Real.smoothTransition.continuous.intervalIntegrable 1 s), h]

variable {n : ℕ} {u v : ComplexModel n → ℝ} {x : ComplexModel n} {B : ℝ}
local notation "X" => ComplexModel n

theorem hessian_ρ (hu : ContDiffAt ℝ 2 u x) (a b : X) :
    realHessian (ρ ∘ u) x a b =
      deriv (deriv ρ) (u x) * fderiv ℝ u x a * fderiv ℝ u x b +
      deriv ρ (u x) * realHessian u x a b := by
  have h₁ : fderiv ℝ (ρ ∘ u) =ᶠ[𝓝 x] fun y => deriv ρ (u y) • fderiv ℝ u y := by
    filter_upwards [hu.eventually (by norm_num)] with y hy
    exact ((ρ_smooth.differentiable (by simp) (u y)).hasDerivAt.comp_hasFDerivAt y
      (hy.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have h₂ := (((contDiff_infty_iff_deriv.mp ρ_smooth).2.differentiable
    (by simp) (u x)).hasDerivAt.comp_hasFDerivAt x (hu.differentiableAt (by norm_num)).hasFDerivAt)
  change HasFDerivAt (fun y => deriv ρ (u y)) _ x at h₂
  have h₃ := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [realHessian_eq_fderiv, realHessian_eq_fderiv, h₁.fderiv_eq,
    fderiv_fun_smul h₂.differentiableAt h₃, h₂.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  ring

def q : X → ℝ := (16:ℝ) • ((fun z : X => ‖z‖^2) + (fun _ => -(3/4:ℝ)))

theorem q_val (x : X) : q x = 16 * (‖x‖^2 - 3/4) := by simp [q, sub_eq_add_neg]

theorem q_smooth : ContDiff ℝ ∞ (q (n := n)) :=
  contDiff_const.smul ((contDiff_norm_sq ℝ).add contDiff_const)

theorem q_hessian (x a b : X) : realHessian q x a b = 32 * ⟪a,b⟫ := by
  have h : ContDiffAt ℝ 2 (fun z : X => ‖z‖^2) x := (contDiff_norm_sq ℝ).contDiffAt
  have hs : ContDiffAt ℝ 2 ((fun z : X => ‖z‖^2) + (fun _ => -(3/4:ℝ))) x :=
    h.add contDiffAt_const
  rw [q, realHessian_smul hs, realHessian_add h contDiffAt_const,
    realHessian_norm_sq, realHessian_const]
  ring

def gap (u : X → ℝ) := q + -u
def correction (u : X → ℝ) := ρ ∘ gap u
def extension (u : X → ℝ) := u + correction u

theorem gap_smooth (hu : ContDiffAt ℝ 2 u x) : ContDiffAt ℝ 2 (gap u) x :=
  (q_smooth.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffAt.add hu.neg

theorem correction_smooth (hu : ContDiffAt ℝ 2 u x) : ContDiffAt ℝ 2 (correction u) x :=
  (ρ_smooth.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffAt.comp x
    (gap_smooth hu)

theorem gap_hessian (hu : ContDiffAt ℝ 2 u x) (a b : X) :
    realHessian (gap u) x a b = 32 * ⟪a,b⟫ - realHessian u x a b := by
  have hq : ContDiffAt ℝ 2 q x :=
    (q_smooth.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffAt
  have hneg : ContDiffAt ℝ 2 (-u) x := hu.neg
  rw [gap, realHessian_add hq hneg, q_hessian, realHessian_neg, sub_eq_add_neg]

theorem gap_deriv (hu : ContDiffAt ℝ 2 u x) (a : X) :
    fderiv ℝ (gap u) x a = fderiv ℝ q x a - fderiv ℝ u x a := by
  have hneg : DifferentiableAt ℝ (-u) x := hu.neg.differentiableAt (by norm_num)
  rw [gap, fderiv_add (q_smooth.differentiable (by simp) x) hneg,
    fderiv_neg, add_apply, neg_apply, sub_eq_add_neg]

theorem correction_psd (hu : ContDiffAt ℝ 2 u x)
    (hB : ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 1) : (complexHessian (correction u) x).PosSemidef := by
  have hgap (a : X) : 0 ≤ realHessian (gap u) x a a := by
    rw [gap_hessian hu, real_inner_self_eq_norm_sq, realHessian_eq_fderiv]
    let H := fderiv ℝ (fderiv ℝ u) x
    have h : ‖H a a‖ ≤ ‖a‖^2 := by
      rw [sq]
      exact ((H a).le_opNorm a).trans (mul_le_mul_of_nonneg_right
        ((H.le_opNorm a).trans (mul_le_of_le_one_left (norm_nonneg a) hB)) (norm_nonneg a))
    have hl : H a a ≤ ‖a‖^2 := (le_abs_self _).trans h
    exact sub_nonneg.mpr (hl.trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num)))
  have hnonneg (a : X) : 0 ≤ realHessian (correction u) x a a := by
    rw [correction, hessian_ρ (gap_smooth hu), dρ, mul_assoc, ← sq]
    exact add_nonneg (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (sq_nonneg _))
      (mul_nonneg (Real.smoothTransition.nonneg _) (hgap _))
  have hc := correction_smooth hu
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (complexHessian_isHermitian hc)
  intro w
  rw [complexHessian_dotProduct_mulVec_eq_leviForm hc w]
  exact Complex.nonneg_iff.mpr
    ⟨div_nonneg (add_nonneg (hnonneg _) (hnonneg _)) (by norm_num), rfl⟩

theorem extension_inside (hx : x ∈ closedBall (0:X) (3/4)) (hu : |u x| ≤ 1) :
    extension u x = u x := by
  have hn : ‖x‖ ≤ 3/4 := by simpa using hx
  have h : gap u x ≤ 0 := by
    simp only [gap, Pi.add_apply, Pi.neg_apply, q_val]
    nlinarith [(abs_le.mp hu).1, norm_nonneg x]
  simp only [extension, correction, Pi.add_apply, Function.comp_apply, ρ_zero h, add_zero]

theorem extension_sphere (hx : x ∈ sphere (0:X) 1) (hu : |u x| ≤ 1) :
    extension u x = ρ 1 + 3 := by
  have hq : q x = 4 := by rw [q_val, mem_sphere_zero_iff_norm.mp hx]; norm_num
  have h : 1 ≤ gap u x := by
    simp only [gap, Pi.add_apply, Pi.neg_apply, hq]
    linarith [(abs_le.mp hu).2]
  simp only [extension, correction, Pi.add_apply, Function.comp_apply, ρ_affine h]
  simp only [gap, Pi.add_apply, Pi.neg_apply, hq]
  ring

end PDEWeak.LLZReference
