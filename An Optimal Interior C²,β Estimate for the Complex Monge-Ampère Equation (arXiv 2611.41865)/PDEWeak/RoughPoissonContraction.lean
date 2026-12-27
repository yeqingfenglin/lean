import PDEWeak.RoughPoissonOscillation

/-!
# Contraction of mean oscillation

A local L² solution of the differentiated Poisson equation has bounded
mean absolute value, independently of the radius. Subtracting this
solution leaves a harmonic distribution, so a compact radial average
recovers the remainder almost everywhere.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology
open PshLines.FirstPass (ComplexModel)
open InteriorCMA.Poisson InteriorCMA.Annuli
noncomputable section
namespace PDEWeak.RoughPoisson
variable {n : ℕ} {o z : ComplexModel n} {F V : ComplexModel n → ℝ} {s r A D B : ℝ}
local notation "X" => ComplexModel n
local notation "d" => Module.finrank ℝ (ComplexModel n)

def twiceVolume (n : ℕ) := (2:ℝ) ^ Module.finrank ℝ (ComplexModel n) *
  volume.real (ball (0 : ComplexModel n) 1)
def mass (n : ℕ) := ∫ y : ComplexModel n, rho n y

theorem twice_vol (z : X) (hs : 0 < s) :
    volume.real (ball z (2*s)) = s^d * twiceVolume n := by
  rw [volume_scaling z (by positivity),mul_pow,twiceVolume]
  ring

theorem relative_vol (z : X) (hs : 0 < s) (hr : 0 < r) :
    volume.real (ball z (2*s)) = (2*s/r)^d * volume.real (ball z r) := by
  rw [volume_scaling z (by positivity),volume_scaling z hr,div_pow]
  field_simp

/-- An L¹ control by a localized function and a constant controls mean
oscillation, with the volume ratio explicit. -/
theorem oscillation_of_error (hF : LocallyIntegrable F volume)
    (hV : LocallyIntegrable V volume) (hs : 0 < s) (hr : 0 < r) (hrs : r ≤ s)
    (hb : (∫ x in ball z (2*s), |V x|) ≤ B * volume.real (ball z (2*s)))
    {c K : ℝ} (he : ∀ᵐ x ∂volume.restrict (ball z r), |F x - c| ≤ |V x| + K) :
    oscillation F z r ≤ 2 * (B * (2*s/r)^d + K) := by
  have : IsFiniteMeasure (volume.restrict (ball z r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hi : Integrable (fun x => |F x - c|) (volume.restrict (ball z r)) :=
    ((ball_int hF z r).sub (integrable_const c)).abs
  have hv : Integrable (fun x => |V x|) (volume.restrict (ball z r)) := (ball_int hV z r).abs
  have hu : (∫ x in ball z r, |V x|) ≤ B * volume.real (ball z (2*s)) :=
    (setIntegral_mono_set (ball_int hV z (2*s)).abs (Eventually.of_forall fun _ => abs_nonneg _)
      (Filter.Eventually.of_forall (ball_subset_ball (by linarith : r ≤ 2*s)))).trans hb
  have h := integral_mono_ae hi (hv.add (integrable_const K)) he
  rw [integral_add' hv (integrable_const K),setIntegral_const,smul_eq_mul] at h
  rw [relative_vol z hs hr] at hu
  apply le_of_mul_le_mul_left _ (vol_pos z hr)
  linarith only [oscillation_le hF z hr c,hu,h]

theorem oscillation_step [NeZero n] (hF : LocallyIntegrable F volume)
    (hV : LocallyIntegrable V volume) (hs : 0 < s) (hr : 0 < r) (hrs : r ≤ s)
    (hA : 0 ≤ A) (ha : ∀ y : X, ‖rho n y‖ ≤ A)
    (hD : 0 ≤ D) (hd : ∀ y : X, ‖fderiv ℝ (rho n) y‖ ≤ D)
    (hb : (∫ x in ball z (2*s), |V x|) ≤ B * volume.real (ball z (2*s)))
    (he : ∀ᵐ x ∂volume.restrict (ball z s),
      approx n s (F-V) x = (F x - V x) * mass n) :
    oscillation F z r ≤ 2 * (B * (2*s/r)^d +
      (D * (r/s) * (twiceVolume n * oscillation F z (2*s)) + A * (B * twiceVolume n)) / mass n) := by
  have hm : 0 < mass n := mass_pos n
  refine oscillation_of_error hF hV hs hr hrs hb (c := approx n s F z / mass n) ?_
  filter_upwards [ae_mono (Measure.restrict_mono (ball_subset_ball hrs) le_rfl) he,
    ae_restrict_mem measurableSet_ball] with x heq hx
  rw [approx_sub hF hV hs x] at heq
  have h₁ : |approx n s V x| ≤ A * (B * twiceVolume n) := by
    apply (approx_le hs (ball_subset_ball hrs hx) hV ha).trans
    rw [div_le_iff₀ (by positivity : 0 < s^d)]
    rw [twice_vol z hs] at hb
    exact (mul_le_mul_of_nonneg_left hb hA).trans_eq (by ring)
  have h₂ : |approx n s F x - approx n s F z| ≤
      D * (r/s) * (twiceVolume n * oscillation F z (2*s)) := by
    apply (approx_diff_le hs hrs hx hF hD hd).trans
    rw [twice_vol z hs,div_le_iff₀ (by positivity : 0 < s^d)]
    exact le_of_eq (by ring)
  have he' : F x - approx n s F z / mass n =
      V x + ((approx n s F x - approx n s F z) - approx n s V x) / mass n := by
    field_simp
    linarith only [heq]
  rw [he']
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_div,abs_of_pos hm]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add h₂ h₁)) hm.le

end PDEWeak.RoughPoisson
