import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Quantitative recovery of Hölder gradients from second differences

This is an alternative interpolation argument for the bootstrap following
Proposition 3.2. We already know differentiability of u. The gain will be
smaller than the full gain in Appendix A, but suffices for iteration.
-/
set_option autoImplicit false
open Metric Set Filter
open scoped Topology
namespace InteriorCMA

/-- The scalar dyadic argument controlling the tail of a slope sequence. -/
theorem dyadic_tail {S : ℝ → ℝ} {L A h a : ℝ}
    (hlim : Tendsto S (𝓝[>] 0) (𝓝 L)) (hh : 0 < h) (ha : 0 < a) (hA : 0 ≤ A)
    (hstep : ∀ r ∈ Ioc (0:ℝ) h, |S r - S (r/2)| ≤ A*r^a) :
    |S h - L| ≤ A/(1-(1/2:ℝ)^a)*h^a := by
  let D := A/(1-(1/2:ℝ)^a)
  have hpos : 0 < 1-(1/2:ℝ)^a :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) ha)
  have hD : 0 ≤ D := div_nonneg hA hpos.le
  let r (k : ℕ) := h * (1/2:ℝ)^k
  have hr (k) : r k ∈ Ioc (0:ℝ) h :=
    ⟨by dsimp [r]; positivity, mul_le_of_le_one_right hh.le
      (pow_le_one₀ (by norm_num) (by norm_num))⟩
  have hs (k) : r (k+1) = r k / 2 := by dsimp [r]; rw [pow_succ]; ring
  have hpow (k) : D*(r (k+1))^a + A*(r k)^a = D*(r k)^a := by
    have he : D*(1-(1/2:ℝ)^a) = A := div_mul_cancel₀ _ hpos.ne'
    rw [hs, div_eq_mul_one_div, Real.mul_rpow (hr k).1.le (by norm_num)]
    linarith [congrArg (fun z => z*(r k)^a) he]
  have htel (k) : |S h - S (r k)| + D*(r k)^a ≤ D*h^a := by
    induction k with
    | zero => simp [r]
    | succ k ih =>
      have hi := hstep _ (hr k)
      rw [← hs] at hi
      linarith [hpow k, abs_sub_le (S h) (S (r k)) (S (r (k+1)))]
  have ht : Tendsto r atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun k => (hr k).1⟩
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul h
  apply le_of_tendsto (tendsto_const_nhds.sub (hlim.comp ht)).abs
  exact Eventually.of_forall (fun k => (le_add_of_nonneg_right
    (mul_nonneg hD (Real.rpow_nonneg (hr k).1.le a))).trans (htel k))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {o x y v : E} {u : E → ℝ} {A a h : ℝ}

/-- Mixed finite differences in the quarter ball at scales ≤ 1/4. -/
def MixedModulus (u : E → ℝ) (o : E) (a A : ℝ) : Prop :=
  ∀ x ∈ closedBall o (1/4), ∀ y ∈ closedBall o (1/4), ∀ h : ℝ, 0 < h → h ≤ 1/4 →
    dist y x ≤ h → ∀ v : E, ‖v‖ = 1 →
    |(u (y+h • v)-u y) - (u (x+h • v)-u x)| ≤ A*h^(1+a)

noncomputable def slopeAt (u : E → ℝ) (x v : E) (h : ℝ) :=
  h⁻¹ * (u (x+h • v)-u x)

theorem step_distance (x : E) (hh : 0 ≤ h) (hv : ‖v‖ = 1) :
    dist (x+h • v) x = h := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh, hv, mul_one]

theorem MixedModulus.slope_bound (hmod : MixedModulus u o a A)
    (ha : 0 < a) (hA : 0 ≤ A) (hx : x ∈ closedBall o (1/8))
    (hd : DifferentiableAt ℝ u x) (hv : ‖v‖ = 1) (hh : 0 < h) (hh1 : h ≤ 1/4) :
    |slopeAt u x v h - fderiv ℝ u x v| ≤ A/(1-(1/2:ℝ)^a)*h^a := by
  have hs : Tendsto (slopeAt u x v) (𝓝[>] 0) (𝓝 (fderiv ℝ u x v)) :=
    (hd.hasFDerivAt.hasLineDerivAt (v := v)).tendsto_slope_zero_right
  apply dyadic_tail hs hh ha hA
  intro r hr
  have hr' := hr.1
  have hd' := step_distance x (half_pos hr').le hv
  have hx' : x ∈ closedBall o (1/4) := closedBall_subset_closedBall (by norm_num) hx
  have hy : x+(r/2) • v ∈ closedBall o (1/4) := by
    apply mem_closedBall.mpr
    linarith [hr.2, mem_closedBall.mp hx, dist_triangle (x+(r/2) • v) x o]
  have ht := hmod _ hx' _ hy _ (half_pos hr') (by linarith [hr.2]) hd'.le v hv
  rw [show x+(r/2) • v+(r/2) • v = x+r • v by module] at ht
  have hpow := Real.rpow_le_rpow (half_pos hr').le (half_le_self hr'.le) (show 0 ≤ 1+a by linarith)
  have h₁ := ht.trans (mul_le_mul_of_nonneg_left hpow hA)
  rw [Real.rpow_add hr', Real.rpow_one] at h₁
  have he : slopeAt u x v r - slopeAt u x v (r/2) =
      ((u (x+r • v) - u (x+(r/2) • v)) - (u (x+(r/2) • v) - u x)) / r := by
    unfold slopeAt
    field_simp
    ring
  rw [he, abs_div, abs_of_pos hr', div_le_iff₀ hr']
  linarith

/-- Quantitative gradient modulus on the eighth ball. -/
theorem MixedModulus.gradient (hmod : MixedModulus u o a A) (ha : 0 < a) (hA : 0 ≤ A)
    (hd : ∀ z ∈ closedBall o (1/8), DifferentiableAt ℝ u z)
    (hx : x ∈ closedBall o (1/8)) (hy : y ∈ closedBall o (1/8)) :
    ‖fderiv ℝ u y - fderiv ℝ u x‖ ≤ (A+2*(A/(1-(1/2:ℝ)^a)))*dist y x ^ a := by
  have hpos : 0 < 1-(1/2:ℝ)^a :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) ha)
  by_cases he : y = x
  · rw [he, sub_self, norm_zero]
    positivity
  let d := dist y x
  have hd0 : 0 < d := dist_pos.mpr he
  have hd1 : d ≤ 1/4 := by
    unfold d
    linarith [dist_triangle_right y x o, mem_closedBall.mp hx, mem_closedBall.mp hy]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have hsx := hmod.slope_bound ha hA hx (hd x hx) hv hd0 hd1
  have hsy := hmod.slope_bound ha hA hy (hd y hy) hv hd0 hd1
  have hsub : closedBall o (1/8) ⊆ closedBall o (1/4) := closedBall_subset_closedBall (by norm_num)
  have hm := hmod x (hsub hx) y (hsub hy) d hd0 hd1 le_rfl v hv
  have hs : |slopeAt u y v d - slopeAt u x v d| ≤ A*d^a := by
    unfold slopeAt
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hd0), inv_mul_le_iff₀ hd0]
    rw [Real.rpow_add hd0, Real.rpow_one] at hm
    linarith
  rw [_root_.sub_apply, Real.norm_eq_abs]
  change _ ≤ (A+2*(A/(1-(1/2:ℝ)^a)))*d^a
  rw [abs_le] at hsx hsy hs ⊢
  constructor <;> linarith

end InteriorCMA
