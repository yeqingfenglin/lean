import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
# The length metric in §5

Distances from zero are infima of lengths over C¹ curves. We prove two
bounds directly from the length integral. The lower bound works for curves
that backtrack or visit points outside the Euclidean ball of the endpoint.
-/

noncomputable section
namespace KahlerRigidity
namespace ExampleMetric
open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {u : ℝ → ℂ} {v : ℝ → E} {lam : ℝ}

/-- The square root of the conformal coefficient on the first complex line. -/
def density (lam r : ℝ) := (1 + r ^ 2) ^ ((lam - 1) / 2)

theorem density_pos (lam r : ℝ) : 0 < density lam r := by unfold density; positivity

/-- Product metric with the ordinary Euclidean norm in the remaining coordinates. -/
def speed (lam : ℝ) (u : ℝ → ℂ) (v : ℝ → E) (t : ℝ) :=
  Real.sqrt ((density lam ‖u t‖ * ‖deriv u t‖)^2 + ‖deriv v t‖^2)

def length (lam : ℝ) (u : ℝ → ℂ) (v : ℝ → E) :=
  ∫ t in (0:ℝ)..1, speed lam u v t

def lengths (lam : ℝ) (z : ℂ) (w : E) : Set ℝ :=
  {l | ∃ (u : ℝ → ℂ) (v : ℝ → E), ContDiff ℝ 1 u ∧ ContDiff ℝ 1 v ∧
    u 0 = 0 ∧ u 1 = z ∧ v 0 = 0 ∧ v 1 = w ∧ length lam u v = l}

def distance (lam : ℝ) (z : ℂ) (w : E) := sInf (lengths lam z w)

omit [CompleteSpace E] in
theorem length_nonneg (lam : ℝ) (u : ℝ → ℂ) (v : ℝ → E) : 0 ≤ length lam u v :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => Real.sqrt_nonneg _)

omit [CompleteSpace E] in
theorem straight_mem (lam : ℝ) (z : ℂ) (w : E) :
    length lam (fun t => t • z) (fun t => t • w) ∈ lengths lam z w := by
  refine ⟨_, _, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> first | fun_prop | simp

omit [CompleteSpace E] in
theorem lengths_bddBelow (lam : ℝ) (z : ℂ) (w : E) : BddBelow (lengths lam z w) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨u,v,_,_,_,_,_,_,rfl⟩
  exact length_nonneg _ _ _

omit [CompleteSpace E] in
theorem speed_continuous (lam : ℝ) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    Continuous (speed lam u v) := by
  unfold speed density
  have h₁ := hu.continuous
  have h₂ := hu.continuous_deriv_one
  have h₃ := hv.continuous_deriv_one
  apply Continuous.sqrt
  apply Continuous.add _ (h₃.norm.pow 2)
  apply Continuous.pow
  apply Continuous.mul _ h₂.norm
  exact ((continuous_const (y := (1:ℝ))).add (h₁.norm.pow 2)).rpow_const
    (fun t => .inl (show 1 + ‖u t‖ ^ 2 ≠ 0 by positivity))

private lemma reach (hv : ContDiff ℝ 1 v) (h₀ : v 0 = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖v t‖ ≤ ∫ r in (0:ℝ)..1, ‖deriv v r‖ := by
  have h := intervalIntegral.norm_integral_le_integral_norm (f := deriv v) (μ := volume) ht.1
  rw [intervalIntegral.integral_deriv_eq_sub (fun r _ => hv.differentiable one_ne_zero r)
      (hv.continuous_deriv_one.intervalIntegrable _ _), h₀, sub_zero] at h
  exact h.trans (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    (hv.continuous_deriv_one.norm.intervalIntegrable _ _))

theorem tail_le_length (lam : ℝ) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (h₀ : v 0 = 0) :
    ‖v 1‖ ≤ length lam u v := by
  refine (reach hv h₀ ⟨zero_le_one, le_rfl⟩).trans ?_
  refine intervalIntegral.integral_mono_on zero_le_one
    (hv.continuous_deriv_one.norm.intervalIntegrable _ _)
    ((speed_continuous lam hu hv).intervalIntegrable _ _) (fun t _ => ?_)
  unfold speed
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

omit [CompleteSpace E] in
theorem head_le_length (hl : 0 < lam) (hupp : lam < 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (h₀ : u 0 = 0) :
    ‖u 1‖ ^ lam ≤ 1 + 2 * length lam u v := by
  let R := ∫ r in (0:ℝ)..1, ‖deriv u r‖
  have hR : ‖u 1‖ ≤ R := reach hu h₀ ⟨zero_le_one, le_rfl⟩
  have hR₀ := (norm_nonneg _).trans hR
  have hd : density lam R * R ≤ length lam u v := by
    unfold R
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.mul hu.continuous_deriv_one.norm).intervalIntegrable _ _)
      ((speed_continuous lam hu hv).intervalIntegrable _ _) (fun t ht => ?_)
    have hc : density lam R ≤ density lam ‖u t‖ := by
      have hh : ‖u t‖ ≤ R := reach hu h₀ ht
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hh 2) _) (by linarith)
    refine (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans ?_
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  refine (Real.rpow_le_rpow (norm_nonneg _) hR hl.le).trans ?_
  rcases le_total R 1 with h | h
  · exact (Real.rpow_le_one hR₀ h hl.le).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (length_nonneg ..)))
  have hpos : 0 < R := zero_lt_one.trans_le h
  have hc : (2 * R) ^ (lam - 1) ≤ density lam R := by
    unfold density
    rw [show (2 * R) ^ (lam - 1) = ((2 * R)^2)^((lam - 1) / 2) by
      rw [← Real.rpow_natCast_mul (by positivity)]; norm_num; ring_nf]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
  calc
    _ ≤ (2 * R) ^ lam := Real.rpow_le_rpow hR₀ (by linarith) hl.le
    _ = (2 * R) ^ (lam - 1) * (2 * R) := by rw [Real.rpow_sub_one (by positivity)]; field_simp
    _ ≤ density lam R * (2 * R) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by linarith

omit [CompleteSpace E] in
private theorem straight_speed (hl : 0 < lam) (hupp : lam < 1) (z : ℂ) (w : E)
    {t : ℝ} (ht : 0 < t) :
    speed lam (fun r => r • z) (fun r => r • w) t ≤
      ‖z‖ ^ lam * t ^ (lam - 1) + ‖w‖ := by
  unfold speed
  rw [((hasDerivAt_id' t).smul_const z).deriv, ((hasDerivAt_id' t).smul_const w).deriv,
    one_smul, one_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have h : density lam (t * ‖z‖) * ‖z‖ ≤ ‖z‖ ^ lam * t ^ (lam - 1) := by
    by_cases hz : z = 0
    · simp [hz, Real.zero_rpow hl.ne']
    have hpos := norm_pos_iff.mpr hz
    have hc : density lam (t * ‖z‖) ≤ (t * ‖z‖) ^ (lam - 1) := by
      unfold density
      rw [show (t * ‖z‖) ^ (lam - 1) = ((t * ‖z‖)^2)^((lam - 1) / 2) by
        rw [← Real.rpow_natCast_mul (by positivity)]; norm_num; ring_nf]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    refine (mul_le_mul_of_nonneg_right hc hpos.le).trans_eq ?_
    rw [Real.mul_rpow ht.le hpos.le, Real.rpow_sub_one hpos.ne']
    field_simp
  refine (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  have ha := pow_le_pow_left₀ (mul_nonneg (density_pos _ _).le (norm_nonneg _)) h 2
  nlinarith [mul_nonneg (by positivity : 0 ≤ ‖z‖ ^ lam * t ^ (lam - 1)) (norm_nonneg w)]

omit [CompleteSpace E] in
theorem distance_le (hl : 0 < lam) (hupp : lam < 1) (z : ℂ) (w : E) :
    distance lam z w ≤ ‖z‖ ^ lam * (1 / lam) + ‖w‖ := by
  refine (csInf_le (lengths_bddBelow ..) (straight_mem lam z w)).trans ?_
  have hu : ContDiff ℝ 1 (fun t : ℝ => t • z) := by fun_prop
  have hv : ContDiff ℝ 1 (fun t : ℝ => t • w) := by fun_prop
  have he : -1 < lam - 1 := by linarith
  have hi : IntervalIntegrable (fun t => ‖z‖ ^ lam * t ^ (lam - 1)) volume (0:ℝ) 1 :=
    (intervalIntegral.intervalIntegrable_rpow' he).const_mul _
  have hh : IntervalIntegrable (fun _ : ℝ => ‖w‖) volume 0 1 := intervalIntegrable_const
  refine (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((speed_continuous lam hu hv).intervalIntegrable _ _) (hi.add hh)
    (fun t ht => straight_speed hl hupp z w ht.1)).trans_eq ?_
  rw [intervalIntegral.integral_add hi hh, intervalIntegral.integral_const_mul,
    integral_rpow (.inl he)]
  simp [Real.zero_rpow hl.ne']

theorem distance_lower (hl : 0 < lam) (hupp : lam < 1) (z : ℂ) (w : E) :
    ‖z‖ ^ lam ≤ 1 + 2 * distance lam z w ∧ ‖w‖ ≤ distance lam z w := by
  have hh : (‖z‖ ^ lam - 1) / 2 ≤ distance lam z w := by
    apply le_csInf ⟨_,straight_mem lam z w⟩
    rintro _ ⟨u,v,hu,hv,h₀,rfl,_,_,rfl⟩
    linarith [head_le_length hl hupp hu hv h₀]
  refine ⟨by linarith, le_csInf ⟨_,straight_mem lam z w⟩ ?_⟩
  rintro _ ⟨u,v,hu,hv,_,_,h₀,rfl,rfl⟩
  exact tail_le_length lam hu hv h₀

end ExampleMetric
end KahlerRigidity
