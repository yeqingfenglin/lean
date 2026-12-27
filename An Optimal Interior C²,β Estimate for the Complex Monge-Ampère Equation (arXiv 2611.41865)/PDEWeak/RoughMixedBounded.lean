import PDEWeak.RoughMixedLimit

/-!
# Distributional mixed trace for bounded measurable lower bounds

Localize the continuous Bedford–Taylor potential on the support of
the test. Pass to the limit using almost everywhere convergence of
the smooth roots and uniform convergence of the correction potentials.
-/
set_option autoImplicit false
set_option maxHeartbeats 1050000
open Filter MeasureTheory Metric Set TopologicalSpace InteriorCMA Laplacian
open scoped Topology ComplexOrder ContDiff
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
noncomputable section
namespace PDEWeak.RoughMixed
variable {n : ℕ}
local notation "X" => ComplexModel n

private theorem corrected_limit {v φ : X → ℝ} {w : ℕ → X → ℝ} {o : X}
    (hv : Continuous v) (hφ : Continuous φ) (hs : tsupport φ ⊆ ball o 2)
    (hw : ∀ j, Continuous (w j)) (hwl : TendstoUniformlyOn w 0 atTop (ball o 2)) :
    Tendsto (fun j => ∫ z, (v z + w j z) * φ z) atTop (𝓝 (∫ z, v z * φ z)) := by
  have hc : HasCompactSupport φ := (isCompact_closedBall o 2).of_isClosed_subset
    (isClosed_tsupport φ) (hs.trans ball_subset_closedBall)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => (|v z| + 1) * |φ z|) ?_ ?_ ?_ ?_
  · filter_upwards with j using ((hv.add (hw j)).mul hφ).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hwl 1 one_pos] with j hj
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hz : z ∈ tsupport φ
    · have hb : |w j z| < 1 := by
        simpa only [Pi.zero_apply,dist_zero_left,Real.norm_eq_abs] using hj z (hs hz)
      exact mul_le_mul_of_nonneg_right
        ((abs_add_le _ _).trans (add_le_add_right hb.le _)) (abs_nonneg _)
    simp [image_eq_zero_of_notMem_tsupport hz]
  · exact ((hv.abs.add continuous_const).mul hφ.abs).integrable_of_hasCompactSupport hc.abs.mul_left
  filter_upwards with z
  by_cases hz : z ∈ tsupport φ
  · simpa only [Pi.zero_apply,add_zero] using
      ((hwl.tendsto_at (hs hz)).const_add (v z)).mul_const (φ z)
  simp [image_eq_zero_of_notMem_tsupport hz]

theorem bounded_distribution {o : X} {u f g φ : X → ℝ} {B : ℝ} {M : Herm n}
    (h : BTSolution (interiorBall o) u f) (hn : 2 ≤ n) (hd : ContinuousOn u (ball o 2))
    (hg : Measurable g) (hb : ∀ z, g z ∈ Icc 0 B)
    (hle : ∀ᵐ z ∂volume.restrict (ball o 2), g z ^ n ≤ f z)
    (hM : M.PosDef) (hdet : M.det = 1)
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ ball o 2) (hnn : ∀ z, 0 ≤ φ z) :
    (n:ℝ) * (∫ z, g z * φ z) ≤ ∫ z, u z * (M * complexHessian φ z).trace.re := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨r,hr,hi⟩ := exists_lt_subset_ball (isClosed_tsupport φ) hs
  have hc : HasCompactSupport φ := (isCompact_closedBall o 2).of_isClosed_subset
    (isClosed_tsupport φ) (hs.trans ball_subset_closedBall)
  obtain ⟨v,hv⟩ := ContinuousMap.exists_restrict_eq (show IsClosed (closedBall o r) from isClosed_closedBall)
    ⟨_,continuousOn_iff_continuous_domRestrict.mp (hd.mono (closedBall_subset_ball hr))⟩
  let Ω : Opens X := ⟨ball o r, isOpen_ball⟩
  have ho : Ω ≤ interiorBall o := ball_subset_ball hr.le
  have he : EqOn u v (Ω : Set X) := fun z hz =>
    (DFunLike.congr_fun hv ⟨z,ball_subset_closedBall hz⟩).symm
  have hle' : ∀ᵐ x ∂volume.restrict (Ω : Set X), g x ^ n ≤ f x :=
    ae_mono (Measure.restrict_mono ho le_rfl) hle
  obtain ⟨p,w,hp,hb',hl,hw,hwl,hsub⟩ := perturbations hn ho
    ((h.restrict ho).congr_potential he) hg hb hle'
  have hp' : Tendsto (fun j => ∫ z, p j z * φ z) atTop (𝓝 (∫ z, g z * φ z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => (B+1)*φ z) ?_
      ((hφ.continuous.integrable_of_hasCompactSupport hc).const_mul _) ?_ ?_
    · exact fun j => ((hp j).mul hφ.continuous).aestronglyMeasurable
    · intro j
      filter_upwards with z
      rw [Real.norm_of_nonneg (mul_nonneg (hb' j z).1 (hnn z))]
      exact mul_le_mul_of_nonneg_right (hb' j z).2 (hnn z)
    · filter_upwards [hl] with z hz using hz.mul_const _
  obtain ⟨ht,hts⟩ := trace_test hM hφ
  have he' : (∫ z, u z * (M * complexHessian φ z).trace.re) =
      ∫ z, v z * (M * complexHessian φ z).trace.re := by
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ tsupport (fun y => (M * complexHessian φ y).trace.re)
    · rw [he (hi (hts hz))]
    have hz' := image_eq_zero_of_notMem_tsupport hz
    change (M * complexHessian φ z).trace.re = 0 at hz'
    rw [hz', mul_zero, mul_zero]
  rw [he']
  apply le_of_tendsto_of_tendsto (hp'.const_mul (n:ℝ))
    (corrected_limit v.continuous ht (hts.trans hs) hw hwl)
  filter_upwards with j
  exact (hsub j).distribution (v.continuous.add (hw j)) (hp j)
    (fun z => (hb' j z).1) hM hdet hφ hc hi hnn

end PDEWeak.RoughMixed
