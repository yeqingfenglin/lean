import HessianEstimates.MeanField

/-!
# Entropy and the compactness branch of Section 5

We prove the entropy inequality used in (5.3) directly at a mean field
solution and use it to estimate the energy. The argument needs only the
elementary logarithmic inequality for the ratio of two positive densities.
-/

noncomputable section
namespace HessianEstimates.Classical
open MeasureTheory Set

variable {n k : ℕ} {Ω : Set (Space n)} {u : Space n → ℝ} {γ t : ℝ}

private theorem entropy_pointwise (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Real.log y * x + x ≤ Real.log x * x + y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne', le_sub_iff_add_le, le_div_iff₀ hx] at h
  linarith

/-- The direction of the Gibbs variational inequality used in Case 1. -/
theorem MeanField.entropy_bound (h : MeanField Ω k u γ) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hv : volume Ω ≠ 0) (hu : Regular Ω k u) (t : ℝ) :
    t * energy Ω k u - Real.log (partition Ω u t) ≤ entropy Ω k u := by
  have hz := partition_pos hb hv hu.continuous t
  have hg := partition_pos hb hv hu.continuous γ
  have h1 := (hu.energy_integrable hΩ hb).integrable.const_mul t
  have h2 := hu.integrable.integrable.const_mul (Real.log (partition Ω u t))
  have h3 := (h.entropy_identity hΩ hb hv hu).1.integrable
  have h4 : IntegrableOn (density Ω u t) Ω := (exp_integrable hb hu.continuous t).integrable.div_const _
  have hi := hu.integrable.integrable
  have hle : (fun x => t * (-u x * S k u x) - Real.log (partition Ω u t) * S k u x + S k u x)
      ≤ᵐ[volume.restrict Ω] fun x => Real.log (S k u x) * S k u x + density Ω u t x := by
    filter_upwards [h] with x hx
    have hs : 0 < S k u x := by rw [hx]; exact div_pos (Real.exp_pos _) hg
    have ht := entropy_pointwise (S k u x) (density Ω u t x) hs (div_pos (Real.exp_pos _) hz)
    rw [show Real.log (density Ω u t x) = -t * u x - Real.log (partition Ω u t) by
      rw [density, Real.log_div (Real.exp_pos _).ne' hz.ne', Real.log_exp]] at ht
    linarith
  have hbnd := integral_mono_ae ((h1.sub h2).add hi) (h3.add h4.integrable) hle
  rw [integral_add' (h1.sub h2) hi, integral_add' h3 h4.integrable, integral_sub' h1 h2,
    integral_const_mul, integral_const_mul, h.unit_mass hb hv hu.continuous,
    density_integral hb hv hu.continuous, mul_one] at hbnd
  exact le_of_add_le_add_right hbnd

/-- The energy bound following (5.6), in a direct quantitative form.
Here `A` is an upper bound for log Zₜ, `B` a lower bound for the free
energy, and the denominator is positive in the compactness regime. -/
theorem MeanField.energy_bound (h : MeanField Ω k u γ) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hv : volume Ω ≠ 0) (hu : Regular Ω k u)
    (hg : 0 < γ) (ht : γ * ((k : ℝ) / (k + 1)) < t)
    {A B : ℝ} (ha : Real.log (partition Ω u t) ≤ A) (hB : B ≤ freeEnergy Ω k u γ) :
    energy Ω k u ≤ (A - γ * B) / (t - γ * ((k : ℝ) / (k + 1))) := by
  have he := h.entropy_bound hΩ hb hv hu t
  unfold freeEnergy at hB
  rw [le_sub_comm, div_le_iff₀ hg] at hB
  rw [le_div_iff₀ (sub_pos.mpr ht)]
  linarith

/-- A uniform upper bound with a fixed gap above the critical exponent,
a fixed positive bound on γ, and a common lower bound for free energy. -/
theorem MeanField.uniform_energy (h : MeanField Ω k u γ) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hv : volume Ω ≠ 0) (hu : Regular Ω k u)
    {A B Γ : ℝ} (hg : 0 < γ) (hΓ : γ ≤ Γ) (ht : Γ * ((k : ℝ) / (k + 1)) < t)
    (ha : Real.log (partition Ω u t) ≤ A) (hB : -B ≤ freeEnergy Ω k u γ)
    (ha0 : 0 ≤ A) (hB0 : 0 ≤ B) :
    energy Ω k u ≤ (A + Γ * B) / (t - Γ * ((k : ℝ) / (k + 1))) := by
  have hle := mul_le_mul_of_nonneg_right hΓ (by positivity : 0 ≤ (k : ℝ) / (k + 1))
  apply le_trans (h.energy_bound hΩ hb hv hu hg (hle.trans_lt ht) ha hB)
  rw [mul_neg, sub_neg_eq_add]
  exact div_le_div₀ (add_nonneg ha0 (mul_nonneg (hg.le.trans hΓ) hB0))
    (add_le_add_right (mul_le_mul_of_nonneg_right hΓ hB0) A) (sub_pos.mpr ht) (sub_le_sub_left hle t)

/-- Testing (1.5) on the identically zero potential. -/
theorem G_zero (k : ℕ) (γ : ℝ) (Ω : Set (Space n)) (hv : 0 < volume.real Ω) :
    G Ω k 0 γ = 0 := by
  simp [G, partition, energy, div_self hv.ne']

/-- The part of Case 1 through the uniform energy bound. The only use of
maximality is comparison with the zero function. Given a common upper
bound on the partition functions as in (5.2), the right hand side is
independent of the solution and of its parameter γ ≤ Γ. -/
theorem MeanField.energy_of_partition_bound (h : MeanField Ω k u γ) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hv : volume Ω ≠ 0) (hu : Regular Ω k u)
    {A Γ : ℝ} (hg : 0 < γ) (hΓ : γ ≤ Γ) (ht : Γ * ((k : ℝ) / (k + 1)) < t)
    (ha : partition Ω u t ≤ A) (hmax : G Ω k 0 γ ≤ G Ω k u γ)
    (hn : ∀ x ∈ Ω, u x ≤ 0) :
    energy Ω k u ≤ (Real.log A - Real.log (volume.real Ω)) /
      (t - Γ * ((k : ℝ) / (k + 1))) := by
  have hv' : 0 < volume.real Ω := ENNReal.toReal_pos hv hb.measure_lt_top.ne
  rw [G_zero _ _ _ hv', h.functional_identity hΩ hb hv hu hg, sub_nonneg] at hmax
  have he := h.entropy_bound hΩ hb hv hu t
  have hZ := Real.log_le_log (partition_pos hb hv hu.continuous t) ha
  unfold freeEnergy at hmax
  rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hg] at hmax
  have hle : energy Ω k u * (t - γ * ((k : ℝ) / (k + 1))) ≤
      Real.log A - Real.log (volume.real Ω) := by linarith
  rw [le_div_iff₀ (sub_pos.mpr ht)]
  have hsign : 0 ≤ energy Ω k u := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem hΩ.measurableSet, h] with x hx heq
    rw [heq]
    exact mul_nonneg (neg_nonneg.mpr (hn x hx)) (div_pos (Real.exp_pos _)
      (partition_pos hb hv hu.continuous γ)).le
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_right hΓ (by positivity)) t) hsign) hle

end HessianEstimates.Classical

