import HessianEstimates.Maximum
import HessianEstimates.MeanField

/-!
# Section 2 on a bounded Euclidean domain

These implications isolate comparison and isocapacity as the two inputs
from Hessian potential theory. Every operator, mass, norm and exponential
integral in the conclusions is evaluated on the original classical function.
-/

noncomputable section
namespace HessianEstimates.Classical
open MeasureTheory Set Metric

variable {n k : ℕ} {Ω : Set (Space n)} {u : Space n → ℝ}
  {C p α l β : ℝ}

/-- The classical strong bound in the strict subcritical range. -/
theorem subcritical (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hk : 0 < k) (hn : 2 * k < n) (hu : Regular Ω k u)
    (hz : ∀ x ∈ frontier Ω, u x = 0)
    (hc : Comparison Ω k) (hC : 0 ≤ C)
    (iso : PowerIsocapacity (volume.restrict Ω) (tests Ω k) C (n / ((n : ℝ) - 2 * k)))
    (hp : 1 ≤ p) (hpq : p < k * (n / ((n : ℝ) - 2 * k))) :
    IntegrableOn (fun x => |u x| ^ p) Ω ∧
      (∫ x in Ω, |u x| ^ p) ^ p⁻¹ ≤
        (volume.real Ω + C * p / (k * (n / ((n : ℝ) - 2 * k)) - p)) ^ p⁻¹ *
          (∫ x in Ω, S k u x) ^ (k : ℝ)⁻¹ := by
  let _ := test_nonempty Ω hk
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let D := data hΩ hb hu hz hc
  have hn' : 2 * (k : ℝ) < n := by exact_mod_cast hn
  have hu0 := nonpositive hΩ hb (by omega) hk hu hz
  have he : 0 < (n : ℝ) / (n - 2 * k) := div_pos (by linarith) (by linarith)
  obtain ⟨_, hi, hle⟩ := D.lp_below_endpoint hk hC he iso (by linarith : 0 < p) hpq
  have hEq : (fun x => (D.depth x).toReal ^ p) =ᵐ[volume.restrict Ω] fun x => |u x| ^ p := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    dsimp only [D]
    rw [depth_eq hΩ hb hu hz hc hx, ENNReal.toReal_ofReal (neg_nonneg.mpr (hu0 x hx)),
      abs_of_nonpos (hu0 x hx)]
  rw [integral_congr_ae hEq, measureReal_restrict_apply_univ, ComparisonData.scale,
    show D.limit.real univ = _ from mass_eq hΩ hk hu.admissible hu.integrable] at hle
  exact ⟨hi.congr hEq, hle⟩

/-- The critical parameter in (1.3). -/
def alphaZero (n k : ℕ) :=
  (n : ℝ) * (volume.real (ball (0 : Space n) 1) * n.choose k) ^ (2 / (n : ℝ))

theorem positive_mass (hΩ : IsOpen Ω) (hk : 0 < k) (hu : Regular Ω k u)
    (hE : 0 < energy Ω k u) : 0 < ∫ x in Ω, S k u x := by
  have hn : 0 ≤ᵐ[volume.restrict Ω] S k u :=
    (ae_restrict_mem hΩ.measurableSet).mono (fun x hx => hu.admissible.2 k hk le_rfl x hx)
  by_contra! h
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hu.integrable.integrable).mp
    (le_antisymm h (integral_nonneg_of_ae hn))
  have he : (fun x => -u x * S k u x) =ᵐ[volume.restrict Ω] fun _ => 0 := by
    filter_upwards [hz] with x hx
    rw [hx, Pi.zero_apply, mul_zero]
  unfold energy at hE
  rw [integral_congr_ae he, integral_zero] at hE
  exact lt_irrefl _ hE

/-- The Brezis–Merle inequality (1.2) under the comparison and isocapacitary
hypotheses in the critical dimension, for the full β interval (1.3). -/
theorem critical (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hk : 0 < k) (hn : n = 2 * k) (hu : Regular Ω k u)
    (hz : ∀ x ∈ frontier Ω, u x = 0)
    (hE : 0 < energy Ω k u)
    (hc : Comparison Ω k) (hC : 1 ≤ C) (hβ : β ∈ Icc (1 : ℝ) ((n + 2) / (n : ℝ)))
    (iso : ∀ b ∈ Icc (1 : ℝ) ((n + 2) / (n : ℝ)), ExpIsocapacity (volume.restrict Ω) (tests Ω k)
      (C * volume.real Ω) (alphaZero n k) (b / ((k : ℝ) + 1)))
    (hl : 0 < l) (hla : l < alphaZero n k) :
    let M := ∫ x in Ω, S k u x
    let f := fun x => Real.exp (l * (-u x / M ^ (k : ℝ)⁻¹) ^ (k * β / ((k : ℝ) + 1)))
    IntegrableOn f Ω ∧ (∫ x in Ω, f x) ≤ alphaZero n k * C / (alphaZero n k - l) * volume.real Ω := by
  let _ := test_nonempty Ω hk
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let D := data hΩ hb hu hz hc
  have hu0 := nonpositive hΩ hb (by omega) hk hu hz
  have hM := positive_mass hΩ hk hu hE
  have hβ' := zero_lt_one.trans_le hβ.1
  have hm : D.limit.real univ = ∫ x in Ω, S k u x := mass_eq hΩ hk hu.admissible hu.integrable
  have hv : (volume.restrict Ω).real univ ≤ C * volume.real Ω := by
    rw [measureReal_restrict_apply_univ]
    exact le_mul_of_one_le_left measureReal_nonneg hC
  obtain ⟨_, hi, hle⟩ := D.brezis_merle hk (hm.symm ▸ hM) hv hl hla (by positivity) (iso β hβ)
  let f := fun x => Real.exp (l * (-u x / (∫ x in Ω, S k u x) ^ (k : ℝ)⁻¹) ^
    (k * β / ((k : ℝ) + 1)))
  have he : (fun x => Real.exp (l * D.normalized x ^ (k * (β / ((k : ℝ) + 1))))) =ᵐ[volume.restrict Ω] f := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    unfold ComparisonData.normalized ComparisonData.scale f
    rw [hm, show D.depth x = _ from depth_eq hΩ hb hu hz hc hx,
      ENNReal.toReal_ofReal (neg_nonneg.mpr (hu0 x hx)), ← mul_div_assoc]
  rw [integral_congr_ae he] at hle
  exact ⟨hi.congr he, hle.trans_eq (by ring)⟩

end HessianEstimates.Classical

