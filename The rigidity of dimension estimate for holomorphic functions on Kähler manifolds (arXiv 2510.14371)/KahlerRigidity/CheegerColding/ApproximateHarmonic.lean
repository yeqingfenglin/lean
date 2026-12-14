import KahlerRigidity.CheegerColding.WeakTest
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Local uniform harmonic approximation implies the weak equation

Transfer the Euclidean Laplacian across compactly supported tests by two
integrations by parts, then approximate only on the support of the test.
The approximants may depend on the real component, the ball and the accuracy.
-/

noncomputable section
set_option autoImplicit false
namespace KahlerRigidity.CheegerColding

open MeasureTheory Metric Laplacian InnerProductSpace
open scoped ContDiff

variable {k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin k)
variable {f g : EuclideanSpace ℝ (Fin k) → ℝ}

private theorem smooth_direction (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem laplace_directions (hf : ContDiff ℝ ∞ f) :
    Δ f = fun x => ∑ i : Fin k, fderiv ℝ
      (fun y => fderiv ℝ f y (EuclideanSpace.basisFun (Fin k) ℝ i)) x
      (EuclideanSpace.basisFun (Fin k) ℝ i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin k) ℝ)]
  funext x
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
    (differentiableAt_const _)]
  simp

private theorem compact_laplacian (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    Continuous (Δ f) ∧ HasCompactSupport (Δ f) := by
  rw [laplace_directions hf]
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  refine ⟨continuous_finsetSum _ fun i _ =>
    (smooth_direction (smooth_direction hf (b i)) (b i)).continuous, hs.mono' ?_⟩
  intro x hx
  by_contra h
  apply hx
  refine Finset.sum_eq_zero fun i _ => ?_
  have ht : x ∉ tsupport (fun y => fderiv ℝ f y (b i)) :=
    fun hy => h (tsupport_fderiv_apply_subset ℝ _ hy)
  rw [fderiv_of_notMem_tsupport ℝ ht]
  rfl

private theorem integral_one_direction (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport f) (v : E) :
    (∫ x, fderiv ℝ (fun y => fderiv ℝ f y v) x v * g x) =
      ∫ x, f x * fderiv ℝ (fun y => fderiv ℝ g y v) x v := by
  have hi {u w : E → ℝ} (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
      (hc : HasCompactSupport u) : Integrable (fun x => u x * w x) volume :=
    (hu.continuous.mul hw.continuous).integrable_of_hasCompactSupport hc.mul_right
  have h₁ := smooth_direction hf v
  have h₂ := smooth_direction hg v
  have hc := hs.fderiv_apply ℝ v
  have A := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun y => fderiv ℝ f y v) (g := g) (v := v)
    (hi (smooth_direction h₁ v) hg (hc.fderiv_apply ℝ v)) (hi h₁ h₂ hc)
    (hi h₁ hg hc) (fun x _ => h₁.differentiable (by simp) x)
    (fun x _ => hg.differentiable (by simp) x)
  have B := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := f) (g := fun y => fderiv ℝ g y v) (v := v)
    (hi h₁ h₂ hc) (hi hf (smooth_direction h₂ v) hs) (hi hf h₂ hs)
    (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => h₂.differentiable (by simp) x)
  rw [B, A, neg_neg]

/-- The Euclidean Green identity with only the first factor compactly supported. -/
theorem integral_laplacian_mul_eq (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) :
    (∫ x, (Δ f) x * g x) = ∫ x, f x * (Δ g) x := by
  rw [laplace_directions hf, laplace_directions hg]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun _ _ => integral_one_direction hf hg hs _
  · exact fun i _ => (hf.continuous.mul
      (smooth_direction (smooth_direction hg _) _).continuous).integrable_of_hasCompactSupport
        hs.mul_right
  · exact fun i _ => ((smooth_direction (smooth_direction hf _) _).continuous.mul
      hg.continuous).integrable_of_hasCompactSupport
        ((hs.fderiv_apply ℝ _).fderiv_apply ℝ _).mul_right

/-- Real harmonic approximation on each fixed ball suffices to test the
complex limit against every compactly supported smooth Laplacian. -/
theorem distributional_of_approximation (F : E → ℂ) (hF : Continuous F)
    (hp : ∀ (l : ℂ →L[ℝ] ℝ) (R : ℝ), 0 < R → ∀ ε : ℝ, 0 < ε →
      ∃ h : E → ℝ, ContDiff ℝ ∞ h ∧ (∀ z, (Δ h) z = 0) ∧
        ∀ z ∈ closedBall 0 R, |l (F z) - h z| ≤ ε) :
    DistributionalHarmonic F := by
  refine ⟨hF, fun ψ hψ hs => ?_⟩
  obtain ⟨hc, ht⟩ := compact_laplacian hψ hs
  obtain ⟨R, hR, hball⟩ := ht.isCompact.isBounded.subset_closedBall_lt 0 0
  have hi : Integrable (fun x => (Δ ψ) x • F x) volume :=
    (hc.smul hF).integrable_of_hasCompactSupport ht.smul_right
  have htest (l : ℂ →L[ℝ] ℝ) : l (∫ x, (Δ ψ) x • F x) = 0 := by
    rw [← l.integral_comp_comm hi]
    simp only [map_smul, smul_eq_mul]
    let C := ∫ x, ‖(Δ ψ) x‖
    let I := ∫ x, (Δ ψ) x * l (F x)
    have hC : 0 ≤ C := integral_nonneg fun x => norm_nonneg _
    by_contra hne
    have hI : 0 < ‖I‖ := norm_pos_iff.mpr hne
    let ε := ‖I‖ / (C+1)
    have hε : 0 < ε := div_pos hI (by positivity)
    obtain ⟨h, hh, hΔ, hclose⟩ := hp l R hR ε hε
    have hz : (∫ x, (Δ ψ) x * h x) = 0 := by
      rw [integral_laplacian_mul_eq hψ hs hh]
      simp [hΔ]
    have hi₁ : Integrable (fun x => (Δ ψ) x * l (F x)) volume :=
      (hc.mul (l.continuous.comp hF)).integrable_of_hasCompactSupport ht.mul_right
    have hi₂ : Integrable (fun x => (Δ ψ) x * h x) volume :=
      (hc.mul hh.continuous).integrable_of_hasCompactSupport ht.mul_right
    have he : I = ∫ x, ((Δ ψ) x * l (F x) - (Δ ψ) x * h x) := by
      rw [integral_sub hi₁ hi₂, hz, sub_zero]
    have hb : ‖I‖ ≤ C * ε := by
      unfold C
      rw [he, ← integral_mul_const]
      refine (norm_integral_le_integral_norm _).trans ?_
      apply integral_mono (hi₁.sub hi₂).norm
        ((hc.integrable_of_hasCompactSupport ht).norm.mul_const ε)
      intro x
      simp only [Pi.sub_apply, ← mul_sub, norm_mul]
      by_cases hx : x ∈ tsupport (Δ ψ)
      · rw [Real.norm_eq_abs (l (F x) - h x)]
        exact mul_le_mul_of_nonneg_left (hclose x (hball hx)) (norm_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have := (div_mul_cancel₀ ‖I‖ (by positivity : C+1 ≠ 0) : ε * (C+1) = ‖I‖)
    nlinarith only [this, hε, hb]
  exact Complex.ext (htest Complex.reCLM) (htest Complex.imCLM)

end KahlerRigidity.CheegerColding

