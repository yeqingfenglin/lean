import PDEWeak.RoughHessianKernel
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Strong L² convergence of the normalized mollifications

Jensen's inequality and preservation of the integral give an L²
contraction. In the parallelogram identity the square of the sum is
bounded below by its minimum with four times the original square.
That minimum converges by dominated convergence on the whole space.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory PshLines
open scoped Topology ContDiff Convolution ENNReal
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak.Rough

variable {n : ℕ} {F : ComplexModel n → ℝ}
local notation "X" => ComplexModel n

private theorem approx_sq_le (hF : MemLp F 2 volume) (j : ℕ) (x : X) :
    approx F j x ^ 2 ≤ approx (fun y => F y ^ 2) j x := by
  let k (y : X) := (bump n j).normed volume (y-x)
  let m := approx F j x
  have hi : Integrable (fun y => F y * k y) volume :=
    integrable_translationPairing (hF.locallyIntegrable (by norm_num))
      (bump n j).hasCompactSupport_normed (bump n j).continuous_normed x
  have hj : Integrable (fun y => F y ^ 2 * k y) volume :=
    integrable_translationPairing hF.integrable_sq.locallyIntegrable
      (bump n j).hasCompactSupport_normed (bump n j).continuous_normed x
  have hk : Integrable k volume := (bump n j).integrable_normed.comp_sub_right x
  have hk1 : (∫ y, k y) = 1 := by
    unfold k
    rw [integral_sub_right_eq_self,(bump n j).integral_normed]
  have hm : (∫ y, F y * k y) = m := rfl
  have h : 0 ≤ ∫ y, F y ^ 2 * k y - 2*m * (F y * k y) + m^2 * k y := by
    apply integral_nonneg
    intro y
    have hp : 0 ≤ k y := (bump n j).nonneg_normed _
    change 0 ≤ F y ^ 2 * k y - 2*m * (F y * k y) + m^2 * k y
    exact (mul_nonneg (sq_nonneg (F y-m)) hp).trans_eq (by ring)
  rw [integral_add (hj.sub' (hi.const_mul _)) (hk.const_mul _),
    integral_sub hj (hi.const_mul _),integral_const_mul,integral_const_mul,hk1,hm] at h
  change m^2 ≤ ∫ y, F y^2 * k y
  linarith

/-- Each mollifier is an L² contraction. -/
theorem approx_L2_bound (hF : MemLp F 2 volume) (j : ℕ) :
    MemLp (approx F j) 2 volume ∧
      (∫ x, approx F j x ^ 2) ≤ ∫ x, F x ^ 2 := by
  let T := fun x => F x ^ 2
  have hc : ContDiff ℝ ∞ (approx F j) :=
    contDiff_mollify volume (hF.locallyIntegrable (by norm_num)) _
  have hi : Integrable (approx T j) volume := by
    rw [approx, mollify_eq_convolution]
    exact (bump n j).integrable_normed.integrable_convolution _ hF.integrable_sq
  have he : (∫ x, approx T j x) = ∫ x, F x ^ 2 := by
    rw [approx, mollify_eq_convolution, integral_convolution _
      (bump n j).integrable_normed (show Integrable T volume from hF.integrable_sq),
      (bump n j).integral_normed,ContinuousLinearMap.lsmul_apply,one_smul]
  have hi' : Integrable (fun x => approx F j x ^ 2) volume := by
    refine hi.mono' (hc.continuous.pow 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact approx_sq_le hF j x
  exact ⟨(memLp_two_iff_integrable_sq hc.continuous.aestronglyMeasurable).mpr hi',
    (integral_mono hi' hi (approx_sq_le hF j)).trans_eq he⟩

private theorem strong_sq (hF : MemLp F 2 volume) :
    Tendsto (fun j => ∫ x, (approx F j x - F x)^2) atTop (𝓝 0) := by
  let g (j : ℕ) (x : X) := min ((approx F j x + F x)^2) (4*F x^2)
  have hM : Integrable (fun x => 4*F x^2) volume := hF.integrable_sq.const_mul 4
  have hgm (j : ℕ) : AEStronglyMeasurable (g j) volume := by
    have hsum := ((approx_L2_bound hF j).1.add hF).integrable_sq
    exact (hsum.aemeasurable.min hM.aemeasurable).aestronglyMeasurable
  have hgb (j : ℕ) : ∀ᵐ x ∂volume, ‖g j x‖ ≤ 4*F x^2 := by
    filter_upwards with x
    have hp : 0 ≤ g j x := le_min (sq_nonneg _) (by positivity)
    rw [Real.norm_of_nonneg hp]
    exact min_le_right _ _
  have hlim : Tendsto (fun j => ∫ x, g j x) atTop (𝓝 (∫ x, 4*F x^2)) := by
    apply tendsto_integral_of_dominated_convergence _ hgm hM hgb
    have hae : ∀ᵐ x ∂volume, Tendsto (fun j => approx F j x) atTop (𝓝 (F x)) :=
      ae_tendsto_mollify volume (hF.locallyIntegrable (by norm_num)) (1/32) (by norm_num)
    filter_upwards [hae] with x hx
    have he := (((hx.add_const (F x)).pow 2).min
      (tendsto_const_nhds (x := 4*F x^2)))
    rw [show (F x + F x)^2 = 4*F x^2 by ring, min_self] at he
    exact he
  rw [integral_const_mul] at hlim
  have hu := hlim.const_sub (4 * ∫ x, F x^2)
  rw [sub_self] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun j => integral_nonneg (fun _ => sq_nonneg _)) ?_
  intro j
  obtain ⟨hf,hle⟩ := approx_L2_bound hF j
  have hi := hf.integrable_sq.const_mul (2:ℝ)
  have hj := hF.integrable_sq.const_mul (2:ℝ)
  have hij : Integrable (fun x => 2 * approx F j x ^ 2 + 2 * F x ^ 2) volume := hi.add hj
  have hg : Integrable (g j) volume := hM.mono' (hgm j) (hgb j)
  have h : (∫ x, (approx F j x - F x)^2) ≤
      ∫ x, 2 * approx F j x ^ 2 + 2 * F x ^ 2 - g j x := by
    apply integral_mono (hf.sub hF).integrable_sq ((hi.add hj).sub hg)
    intro x
    change (approx F j x - F x)^2 ≤ 2 * approx F j x ^ 2 + 2 * F x ^ 2 - g j x
    have hs : g j x ≤ (approx F j x + F x)^2 := min_le_left _ _
    linarith only [hs]
  rw [integral_sub hij hg, integral_add hi hj, integral_const_mul, integral_const_mul] at h
  change (∫ x, (approx F j x - F x)^2) ≤ 4 * (∫ x, F x^2) - ∫ x, g j x
  linarith only [h,hle]

/-- Strong convergence holds for every square-integrable scalar function,
including zero extensions of L² data on interior balls. -/
theorem approx_tendsto_L2 (hF : MemLp F 2 volume) :
    Tendsto (fun j => eLpNorm (fun x => approx F j x - F x) 2 volume) atTop (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal (strong_sq hF).sqrt
  rw [Real.sqrt_zero,ENNReal.ofReal_zero] at h
  refine h.congr fun j => ?_
  have hf : MemLp (fun x => approx F j x - F x) 2 volume := (approx_L2_bound hF j).1.sub hF
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs,one_div]

end PDEWeak.Rough
