import PoincareLib.Geometry.Riemannian.Comparison.Volume.ModelBounds
import PoincareLib.Geometry.Riemannian.Comparison.Volume.ScalarComparison
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# A signed ray inequality under a negative Ricci lower bound

We integrate the derivative of the product of a test function with
the actual radial density. The value at the end of the minimizing
interval is kept with its sign. The constant only uses a lower bound
on the radius where the test is nonzero.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT.RiemannianMetric
open scoped Topology

namespace CheegerColding

theorem modelS_log_deriv_bound {t A k : ℝ} (hk : 0 ≤ k) (ha : 0 < A) (hat : A ≤ t) :
    Real.cosh (Real.sqrt (k^2) * t) ≤ (A⁻¹ + k) * modelS (k^2) t := by
  rw [Real.sqrt_sq hk]
  have ht := ha.trans_le hat
  have h₁ : 1 ≤ A⁻¹ * modelS (k^2) t := by
    rw [inv_mul_eq_div, le_div_iff₀ ha, one_mul]
    exact hat.trans (self_le_modelS (sq_nonneg k) ht.le)
  have h₂ : k * modelS (k^2) t = Real.sinh (k*t) := by
    rcases hk.eq_or_lt with hk | hk
    · simp [← hk]
    rw [modelS, if_neg (sq_pos_of_pos hk).ne', Real.sqrt_sq hk.le,
      mul_div_cancel₀ _ hk.ne']
  have h₃ : Real.exp (-(k*t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hk ht.le))
  rw [add_mul, h₂, Real.sinh_eq, Real.cosh_eq]
  linarith

/-- A dimension-dependent radial density need only be differentiable
before the terminal radius. No derivative at the cut point is used. -/
theorem radial_density_deriv_le {m : ℕ} (hm : 0 < m)
    {ρ : ℝ → ℝ} {c k A t : ℝ} (hk : 0 ≤ k) (ha : 0 < A) (hat : A ≤ t)
    (ht : t ∈ Ioo 0 c) (hd : DifferentiableAt ℝ ρ t) (hn : 0 ≤ ρ t)
    (hanti : AntitoneOn (fun s => ρ s / modelS (k^2) s ^ m) (Ioo 0 c)) :
    deriv ρ t ≤ (m:ℝ) * (A⁻¹ + k) * ρ t := by
  have hp := modelS_pos (sq_nonneg k) ht.1
  have hder := hd.hasDerivAt.div ((hasDerivAt_modelS (sq_nonneg k) t).pow m)
    (pow_pos hp m).ne'
  have hn' := hanti.derivWithin_nonpos (x := t)
  rw [derivWithin_of_isOpen isOpen_Ioo ht] at hn'
  change deriv (ρ / modelS (k ^ 2) ^ m) t ≤ 0 at hn'
  rw [hder.deriv] at hn'
  simp only [Pi.pow_apply] at hn'
  rw [div_le_iff₀ (sq_pos_of_pos (pow_pos hp m)), zero_mul] at hn'
  have h := sub_nonpos.mp hn'
  have hle := mul_le_mul_of_nonneg_left (modelS_log_deriv_bound hk ha hat)
    (show 0 ≤ ρ t * ((m : ℝ) * modelS (k^2) t ^ (m-1)) by positivity)
  have eq : modelS (k^2) t ^ (m-1) * modelS (k^2) t = modelS (k^2) t ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  apply le_of_mul_le_mul_right _ (pow_pos hp m)
  refine h.trans ?_
  calc
    _ = ρ t * ((m : ℝ) * modelS (k^2) t ^ (m-1)) * Real.cosh (Real.sqrt (k^2) * t) := by ring
    _ ≤ _ := hle
    _ = (m : ℝ) * (A⁻¹ + k) * ρ t * modelS (k^2) t ^ m := by rw [← eq]; ring

/-- A continuous majorant absorbs the singular coefficient of the radial
Jacobian inequality before the endpoint is reached. -/
theorem integral_radial_test_nonneg_of_majorant {m : ℕ} (hm : 0 < m)
    {ρ f B : ℝ → ℝ} {c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k)
    (hρ : ContinuousOn ρ (Icc 0 c)) (hzero : ρ 0 = 0)
    (hd : ∀ t ∈ Ioo 0 c, DifferentiableAt ℝ ρ t)
    (hn : ∀ t ∈ Icc 0 c, 0 ≤ ρ t)
    (hanti : AntitoneOn (fun s => ρ s / modelS (k^2) s ^ m) (Ioo 0 c))
    (hf : ContDiff ℝ 1 f)
    (hpos : ∀ t ∈ Ioo 0 c, 0 ≤ f t)
    (hB : Continuous B) (hs : ∀ t ∈ Ioo 0 c, (m:ℝ)*(t⁻¹+k)*f t ≤ B t) :
    0 ≤ ∫ t in Ioo 0 c, ρ t * (deriv f t + B t) := by
  have hprod := hρ.mul hf.continuous.continuousOn
  have hdprod (t : ℝ) (ht : t ∈ Ioo 0 c) :
      HasDerivAt (fun s => ρ s * f s) (deriv ρ t * f t + ρ t * deriv f t) t :=
    (hd t ht).hasDerivAt.mul (hf.differentiable (by norm_num) t).hasDerivAt
  have hI : IntegrableOn (fun t => ρ t * (deriv f t + B t)) (Icc 0 c) :=
    (hρ.mul ((hf.continuous_deriv le_rfl).add hB).continuousOn).integrableOn_Icc
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hc.le hprod
    (fun t ht => (hdprod t ht).hasDerivWithinAt) hI (fun t ht => by
      have h₁ := radial_density_deriv_le hm hk ht.1 le_rfl ht (hd t ht)
        (hn t (Ioo_subset_Icc_self ht)) hanti
      linarith only [mul_le_mul_of_nonneg_right h₁ (hpos t ht),
        mul_le_mul_of_nonneg_left (hs t ht) (hn t (Ioo_subset_Icc_self ht))])
  have hfc : 0 ≤ f c :=
    ge_of_tendsto (hf.continuous.continuousWithinAt (x := c) (s := Iio c))
      (by filter_upwards [Ioo_mem_nhdsLT hc] with t ht using hpos t ht)
  rw [intervalIntegral.integral_of_le hc.le, integral_Ioc_eq_integral_Ioo, Pi.mul_apply, Pi.mul_apply, hzero,
    zero_mul, sub_zero] at h
  exact (mul_nonneg (hn c ⟨hc.le, le_rfl⟩) hfc).trans h

/-- Test on the actual minimizing interval. The vanishing assumption
is imposed only at interior points where the radius is below A. -/
theorem integral_radial_test_nonneg {m : ℕ} (hm : 0 < m)
    {ρ f : ℝ → ℝ} {c k A : ℝ} (hc : 0 < c) (hk : 0 ≤ k) (ha : 0 < A)
    (hρ : ContinuousOn ρ (Icc 0 c)) (hzero : ρ 0 = 0)
    (hd : ∀ t ∈ Ioo 0 c, DifferentiableAt ℝ ρ t)
    (hn : ∀ t ∈ Icc 0 c, 0 ≤ ρ t)
    (hanti : AntitoneOn (fun s => ρ s / modelS (k^2) s ^ m) (Ioo 0 c))
    (hf : ContDiff ℝ 1 f)
    (hpos : ∀ t ∈ Ioo 0 c, 0 ≤ f t)
    (hs : ∀ t ∈ Ioo 0 c, f t ≠ 0 → A ≤ t) :
    0 ≤ ∫ t in Ioo 0 c, ρ t * (deriv f t + (m:ℝ)*(A⁻¹+k)*f t) := by
  apply integral_radial_test_nonneg_of_majorant hm hc hk hρ hzero hd hn hanti hf hpos
    (B := fun t => (m:ℝ)*(A⁻¹+k)*f t) (continuous_const.mul hf.continuous)
  intro t ht
  by_cases hz : f t = 0
  · simp [hz]
  have hle : t⁻¹ ≤ A⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le ha (hs t ht hz)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add hle le_rfl) (Nat.cast_nonneg _)) (hpos t ht)

end CheegerColding
