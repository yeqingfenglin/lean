import CriticalMT.InteriorSpike
import CriticalMT.LogEndpoint

/-!
# The smooth mean field equation in the mass parameter

With KE-ball coordinates the determinant is taken relative to normalized
volume. The mass parameter of equation (1.8) therefore contributes the
factor Λ/(2π)^n to the normalized right-hand side. We solve for the
radial parameter using the actual integral 1+b.
-/
set_option autoImplicit false
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal ComplexOrder
open KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace CriticalMT.MeanField
variable {n : ℕ} {Λ b : ℝ} {u : E n → ℝ}

def Z (u : E n → ℝ) := ∫ x in unitBall n, Real.exp (-u x) ∂volume0 n

/-- The smooth equation includes extension to a neighborhood of the
closed ball and zero boundary values, through KE-ball's IsSolution. -/
def Solution (Λ : ℝ) (u : E n → ℝ) : Prop :=
  0 < Λ ∧ IsSolution n (Λ / (2 * Real.pi)^n / Z u) u

def criticalMass (n : ℕ) := (2 * Real.pi * ((n:ℝ)+1))^n

def parameter (n : ℕ) (Λ : ℝ) :=
  Λ ^ (1/(n:ℝ)) / (2 * Real.pi * ((n:ℝ)+1) - Λ ^ (1/(n:ℝ)))

theorem radial_mass (hn : 0 < n) (hb : 0 < b) :
    Solution Λ (radialPotential n b) ↔
    Λ = (2 * Real.pi * ((n:ℝ)+1) * b / (1+b))^n := by
  have hz : Z (radialPotential n b) = 1+b := bubble_integral hn hb
  have he : (2 * Real.pi * ((n:ℝ)+1) * b / (1+b))^n =
      radialCoefficient n b * (1+b) * (2 * Real.pi)^n := by
    rw [radialCoefficient,div_pow,mul_pow,mul_pow,pow_succ (1+b)]
    field_simp
  constructor
  · rintro ⟨_,h⟩
    have heq := h.2.2.2.1 0 (by exact mem_ball_self zero_lt_one)
    have heq' := (radial_isSolution n hb).2.2.2.1 0 (by exact mem_ball_self zero_lt_one)
    have hcoef : Λ / (2 * Real.pi)^n / Z (radialPotential n b) = radialCoefficient n b :=
      Complex.ofReal_injective (mul_right_cancel₀
        (show (Real.exp (-radialPotential n b 0) : ℂ) ≠ 0 by exact_mod_cast (Real.exp_pos _).ne')
        (heq.symm.trans heq'))
    rw [hz,div_eq_iff (by positivity),div_eq_iff (by positivity)] at hcoef
    exact hcoef.trans he.symm
  · intro h
    refine ⟨h.symm ▸ (by positivity : 0 < (2 * Real.pi * ((n:ℝ)+1) * b / (1+b))^n),?_⟩
    rw [hz,h,he, mul_div_cancel_right₀ _ (by positivity),mul_div_cancel_right₀ _ (by positivity)]
    exact radial_isSolution n hb

theorem coupling (hn : 0 < n) (hb : 0 < b)
    (he : Λ = (2 * Real.pi * ((n:ℝ)+1) * b / (1+b))^n) :
    Λ < criticalMass n ∧ b = parameter n Λ := by
  let T := 2 * Real.pi * ((n:ℝ)+1)
  have ht : 0 < T := by unfold T; positivity
  have hr : Λ ^ (1/(n:ℝ)) = T*b/(1+b) := by
    rw [he,one_div,Real.pow_rpow_inv_natCast (by positivity) hn.ne']
  have hlt : T*b/(1+b) < T := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨he.trans_lt (pow_lt_pow_left₀ hlt (by positivity) hn.ne'),?_⟩
  change b = Λ ^ (1/(n:ℝ)) / (T - Λ ^ (1/(n:ℝ)))
  rw [hr,eq_div_iff (sub_pos.mpr hlt).ne']
  field_simp
  ring

/-- The explicit solution exists also in complex dimension one. -/
theorem explicit_solution (hn : 0 < n) (hΛ : 0 < Λ) (hlt : Λ < criticalMass n) :
    Solution Λ (radialPotential n (parameter n Λ)) := by
  let T := 2 * Real.pi * ((n:ℝ)+1)
  let r := Λ ^ (1/(n:ℝ))
  have ht : 0 < T := by unfold T; positivity
  have hr : 0 < r := by unfold r; positivity
  have hrn : r^n = Λ := by
    unfold r
    rw [one_div,Real.rpow_inv_natCast_pow hΛ.le hn.ne']
  have hrt : r < T := by
    by_contra! h
    exact hlt.not_ge ((pow_le_pow_left₀ ht.le h n).trans_eq hrn)
  let b := parameter n Λ
  have hb : 0 < b := div_pos hr (sub_pos.mpr hrt)
  apply (radial_mass hn hb).mpr
  have he : T*b/(1+b) = r := by
    rw [div_eq_iff (by positivity)]
    change T*(r/(T-r)) = r*(1+r/(T-r))
    field_simp [(sub_pos.mpr hrt).ne']
    ring
  exact hrn.symm.trans (congrArg (· ^ n) he.symm)

/-- Necessary mass range and pointwise uniqueness on the closed ball. -/
theorem classification (hn : 2 ≤ n) (h : Solution Λ u) :
    0 < Λ ∧ Λ < criticalMass n ∧
    EqOn u (radialPotential n (parameter n Λ)) (closedUnitBall n) := by
  have hn₀ : 0 < n := by omega
  obtain ⟨b,hb,heq,hμ⟩ :=
    KEBallComparator.Targets.smoothPaper.2.2.2.2.1 n hn _ _ h.2
  have hz : Z u = 1+b := by
    rw [← bubble_integral hn₀ hb]
    unfold Z
    apply setIntegral_congr_fun (isOpen_ball.measurableSet : MeasurableSet (unitBall n))
    intro x hx
    exact congrArg (fun y => Real.exp (-y)) (heq (ball_subset_closedBall hx))
  have he : Λ = (2 * Real.pi * ((n:ℝ)+1) * b / (1+b))^n := by
    apply (radial_mass hn₀ hb).mp
    have hz' : Z (radialPotential n b) = Z u := (bubble_integral hn₀ hb).trans hz.symm
    exact ⟨h.1,by rw [hz',hμ]; exact radial_isSolution n hb⟩
  obtain ⟨hlt,he'⟩ := coupling hn₀ hb he
  exact ⟨h.1,hlt,he' ▸ heq⟩

theorem existence_iff (hn : 2 ≤ n) :
    (∃ u : E n → ℝ, Solution Λ u) ↔ 0 < Λ ∧ Λ < criticalMass n := by
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨hu.1,(classification hn hu).2.1⟩
  rintro ⟨hp,hl⟩
  exact ⟨_,explicit_solution (by omega) hp hl⟩

theorem uniqueness (hn : 2 ≤ n) {v : E n → ℝ} (hu : Solution Λ u) (hv : Solution Λ v) :
    EqOn u v (closedUnitBall n) :=
  (classification hn hu).2.2.trans (classification hn hv).2.2.symm

/-- The total mass in the paper's convention is the parameter Λ. -/
theorem mass_eq (h : Solution Λ u) :
    (2 * Real.pi)^n * ((d0TopMeasure u) (unitBall n)).toReal = Λ := by
  have hs := h.2
  have hz : 0 < Z u := by
    by_contra! he
    exact hs.1.not_ge (div_nonpos_of_nonneg_of_nonpos
      (div_nonneg h.1.le (by positivity)) he)
  have hi : IntegrableOn (fun x => Real.exp (-u x)) (unitBall n) (volume0 n) :=
    Integrable.of_integral_ne_zero hz.ne'
  rw [← Measure.restrict_apply_univ,hs.d0TopMeasure_eq,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  simp_rw [ENNReal.ofReal_mul hs.1.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  change _ * (ENNReal.ofReal (Λ / (2 * Real.pi)^n / Z u) * ENNReal.ofReal (Z u)).toReal = _
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hs.1.le,ENNReal.toReal_ofReal hz.le]
  field_simp

end CriticalMT.MeanField
