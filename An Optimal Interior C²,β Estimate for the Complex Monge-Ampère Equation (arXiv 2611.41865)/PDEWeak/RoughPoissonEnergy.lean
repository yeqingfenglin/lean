import PDEWeak.RoughPoissonEnergyTest

/-!
# A local square-integrable Poisson defect

Extend the bounded scalar datum by zero. Transposition produces an L²
solution of the differentiated equation on the whole space. Two applications
of Cauchy–Schwarz give the bound for its mean absolute value on the ball.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Metric Set MeasureTheory TopologicalSpace Filter PshLines Laplacian InnerProductSpace
open scoped Topology ContDiff ENNReal Distributions RealInnerProductSpace
open PshLines.FirstPass (ComplexModel)

namespace PDEWeak.RoughPoisson

namespace Energy

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {s : Set Y} {w : Y → ℝ}

private theorem integral_abs_le (hs : MeasurableSet s) (hf : μ s ≠ ⊤) (v : Lp ℝ 2 μ) :
    (∫ x in s, |v x| ∂μ) ≤ ‖indicatorConstLp 2 hs hf (1 : ℝ)‖ * ‖v‖ := by
  let v' := (Lp.memLp v).norm.toLp (fun x => ‖v x‖)
  have he : v' =ᵐ[μ] fun x => ‖v x‖ := (Lp.memLp v).norm.coeFn_toLp
  have hv : ‖v'‖ ≤ ‖v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [he] with x hx
    rw [hx, norm_norm]
  calc
    _ = ∫ x in s, v' x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae he] with x hx
      rw [hx, Real.norm_eq_abs]
    _ = ⟪indicatorConstLp 2 hs hf (1 : ℝ), v'⟫ :=
      (L2.inner_indicatorConstLp_one hs hf v').symm
    _ ≤ _ := (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))

private theorem norm_data_le (hs : MeasurableSet s) (hf : μ s ≠ ⊤)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ.restrict s, |w x| ≤ B)
    {W : Lp ℝ 2 μ} (he : W =ᵐ[μ] s.indicator w) :
    ‖W‖ ≤ B * ‖indicatorConstLp 2 hs hf (1 : ℝ)‖ := by
  let J := indicatorConstLp 2 hs hf (1 : ℝ)
  have hJ : J =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  have h : ‖W‖ ≤ ‖B • J‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [he, (ae_restrict_iff' hs).mp hb, Lp.coeFn_smul B J, hJ]
      with x hx hb' hs' hj
    rw [hx, hs', Pi.smul_apply, hj]
    by_cases hxs : x ∈ s
    · simpa only [indicator_of_mem hxs, smul_eq_mul, mul_one, Real.norm_eq_abs,
        abs_of_nonneg hB] using hb' hxs
    · simp only [indicator_of_notMem hxs, smul_zero, le_refl]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hB] at h
  exact h

end Energy

variable {n : ℕ} {z : ComplexModel n} {r B : ℝ} {w : ComplexModel n → ℝ}
local notation "X" => ComplexModel n

/-- Local Poisson defect with a scale-independent mean bound. -/
theorem defect (_hr : 0 < r) (hB : 0 ≤ B)
    (hw : MemLp w ∞ (volume.restrict (ball z r)))
    (hb : ∀ᵐ y ∂volume.restrict (ball z r), |w y| ≤ B) (a b : X) :
    ∃ V : X → ℝ, MemLp V 2 volume ∧
      (∫ x in ball z r, |V x|) ≤ (B * ‖a‖ * ‖b‖) * volume.real (ball z r) ∧
      ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ball z r →
        (∫ x, V x * Δ φ x) = ∫ x in ball z r, w x * fderiv ℝ (fderiv ℝ φ) x a b := by
  have hfin : volume (ball z r) ≠ ⊤ := measure_ball_lt_top.ne
  let _ : IsFiniteMeasure (volume.restrict (ball z r)) := isFiniteMeasure_restrict.mpr hfin
  have h2 : MemLp ((ball z r).indicator w) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball).mpr (hw.mono_exponent le_top)
  let W := h2.toLp _
  have he : W =ᵐ[volume] (ball z r).indicator w := h2.coeFn_toLp
  obtain ⟨v, hv, hp⟩ := Energy.solve a b W
  refine ⟨v, Lp.memLp v, ?_, ?_⟩
  · let J := indicatorConstLp 2 measurableSet_ball hfin (1 : ℝ)
    have hj : ‖J‖ ^ 2 = volume.real (ball z r) := by
      rw [← real_inner_self_eq_norm_sq]
      exact (L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
        measurableSet_ball measurableSet_ball hfin hfin).trans (by rw [inter_self])
    have hW : ‖W‖ ≤ B * ‖J‖ := Energy.norm_data_le measurableSet_ball hfin hB hb he
    refine (Energy.integral_abs_le measurableSet_ball hfin v).trans ?_
    calc
      ‖J‖ * ‖v‖ ≤ ‖J‖ * (‖a‖ * ‖b‖ * (B * ‖J‖)) :=
        mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left hW
          (by positivity))) (norm_nonneg _)
      _ = _ := by rw [← hj]; ring
  · intro φ hφ hs
    have hc : HasCompactSupport φ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z r)
        ((subset_tsupport _).trans (hs.trans ball_subset_closedBall))
    rw [hp φ hφ hc, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae ?_
    filter_upwards [he] with x hx
    rw [hx]
    by_cases h : x ∈ ball z r
    · simp only [indicator_of_mem h]
    · simp only [indicator_of_notMem h, zero_mul]

end PDEWeak.RoughPoisson
