import CheegerColding.RadialWeakScalar
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# A test for the change of volume ratios on a dyadic annulus

Subtracting two truncated inverse powers gives a compactly supported
radial field. Its Euclidean divergence is the difference of two
normalized ball indicators away from the two boundary radii.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {a s t : ℝ} {n : ℕ}

def cappedPower (n : ℕ) (a t : ℝ) : ℝ := ((max a t)^n)⁻¹

def ballWeight (n : ℕ) (a t : ℝ) : ℝ := if t < a then (a^n)⁻¹ else 0

def fluxCut (n : ℕ) (s t : ℝ) : ℝ := cappedPower n (s/2) t - cappedPower n s t

theorem locallyLipschitz_cappedPower (n : ℕ) (ha : 0 < a) :
    LocallyLipschitz (cappedPower n a) := by
  intro t
  let f (r : ℝ) := max a r
  let g (r : ℝ) := (r^n)⁻¹
  have hf : LipschitzWith 1 f := LipschitzWith.id.const_max _
  have hpos : 0 < f t := ha.trans_le (le_max_left _ _)
  have hg : ContDiffAt ℝ 1 g (f t) := (contDiffAt_id.pow n).inv (pow_pos hpos n).ne'
  obtain ⟨K,U,hU,hK⟩ := hg.exists_lipschitzOnWith
  exact ⟨_,f ⁻¹' U,hf.continuous.continuousAt hU,hK.comp hf.lipschitzOnWith (fun _ hx => hx)⟩

theorem locallyLipschitz_fluxCut (n : ℕ) (hs : 0 < s) :
    LocallyLipschitz (fluxCut n s) :=
  (locallyLipschitz_cappedPower n (half_pos hs)).sub (locallyLipschitz_cappedPower n hs)

theorem cappedPower_nonneg (n : ℕ) (ha : 0 < a) (t : ℝ) : 0 ≤ cappedPower n a t := by
  unfold cappedPower
  positivity

theorem cappedPower_le (n : ℕ) (ha : 0 < a) {b : ℝ} (hb : a ≤ b) (t : ℝ) :
    cappedPower n b t ≤ (a^n)⁻¹ := by
  have := hb.trans (le_max_left b t)
  unfold cappedPower
  gcongr

theorem fluxCut_zero (n : ℕ) (hs : 0 < s) (ht : s ≤ t) : fluxCut n s t = 0 := by
  rw [fluxCut,cappedPower,cappedPower,max_eq_right ((half_le_self hs.le).trans ht),
    max_eq_right ht,sub_self]

theorem abs_fluxCut_le (n : ℕ) (hs : 0 < s) (t : ℝ) : |fluxCut n s t| ≤ ((s/2)^n)⁻¹ := by
  unfold fluxCut
  rw [abs_le]
  constructor <;> linarith only [cappedPower_nonneg n hs t,cappedPower_nonneg n (half_pos hs) t,
    cappedPower_le n (half_pos hs) le_rfl t,cappedPower_le n (half_pos hs) (half_le_self hs.le) t]

theorem cappedPower_flux (n : ℕ) (ha : 0 < a) (ht : t ≠ a) :
    DifferentiableAt ℝ (cappedPower n a) t ∧
    (n:ℝ) * cappedPower n a t + t * deriv (cappedPower n a) t =
      (n:ℝ) * ballWeight n a t ∧
    |t * deriv (cappedPower n a) t| ≤ (n:ℝ) * (a^n)⁻¹ := by
  rcases lt_or_gt_of_ne ht with h | h
  · have hd : HasDerivAt (cappedPower n a) 0 t := by
      apply (hasDerivAt_const t (a^n)⁻¹).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds h] with r hr
      rw [cappedPower,max_eq_left hr.le]
    refine ⟨hd.differentiableAt,?_,?_⟩
    · simp [cappedPower,ballWeight,h,max_eq_left h.le,hd.deriv]
    · rw [hd.deriv,mul_zero,abs_zero]
      positivity
  have hp := ha.trans h
  have hd : HasDerivAt (cappedPower n a) (-((n:ℝ)*t^(n-1)*1)/(t^n)^2) t := by
    apply (((hasDerivAt_id' t).pow n).inv (pow_pos hp n).ne').congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with r hr
    rw [cappedPower,max_eq_right hr.le]
    rfl
  have he : t * deriv (cappedPower n a) t = -((n:ℝ) * (t^n)⁻¹) := by
    rw [hd.deriv]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel,pow_succ]
      field_simp
      ring
  refine ⟨hd.differentiableAt,?_,?_⟩
  · rw [he,cappedPower,max_eq_right h.le,ballWeight,if_neg h.not_gt,mul_zero,add_neg_cancel]
  · rw [he,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*(t^n)⁻¹)]
    gcongr

theorem fluxCut_deriv (n : ℕ) (hs : 0 < s) (ht : t ≠ s) (ht' : t ≠ s/2) :
    DifferentiableAt ℝ (fluxCut n s) t ∧
    (n:ℝ) * fluxCut n s t + t * deriv (fluxCut n s) t =
      (n:ℝ) * (ballWeight n (s/2) t - ballWeight n s t) ∧
    |t * deriv (fluxCut n s) t| ≤ 2 * n * ((s/2)^n)⁻¹ := by
  obtain ⟨h₁,h₂,h₃⟩ := cappedPower_flux n hs ht
  obtain ⟨h₄,h₅,h₆⟩ := cappedPower_flux n (half_pos hs) ht'
  have hd : deriv (fluxCut n s) t = deriv (cappedPower n (s/2)) t - deriv (cappedPower n s) t :=
    (h₄.hasDerivAt.sub h₁.hasDerivAt).deriv
  refine ⟨h₄.sub h₁,?_,?_⟩
  · rw [hd,fluxCut]
    linarith only [h₂,h₅]
  · rw [hd,mul_sub]
    have hb : (n:ℝ) * (s^n)⁻¹ ≤ (n:ℝ) * ((s/2)^n)⁻¹ := by
      have := half_le_self hs.le
      gcongr
    exact (abs_sub _ _).trans (by linarith only [h₃,h₆,hb])

end CheegerColding
