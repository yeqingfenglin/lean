import InteriorCMA.PotentialLimit
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Pairing a mollified Hessian entry against a smooth test

The density in the convolution is only locally integrable. Compact
support in the two other factors localizes Fubini. Two integrations by
parts move the derivatives from the kernel onto the test function.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
open Filter Metric Set MeasureTheory Laplacian InteriorCMA.Poisson
open scoped ContDiff Topology Pointwise
noncomputable section
namespace PDEWeak.RoughPoisson.Mean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {u p φ : E → ℝ}

def D (a b : E) (p : E → ℝ) (x : E) : ℝ := fderiv ℝ (fderiv ℝ p) x a b

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem smoothD (hp : ContDiff ℝ ∞ p) (a b : E) : ContDiff ℝ ∞ (D a b p) :=
  (((contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp hp).2).2.clm_apply
    contDiff_const).clm_apply contDiff_const)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem compactD (hp : HasCompactSupport p) (a b : E) : HasCompactSupport (D a b p) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (show IsCompact (tsupport (fderiv ℝ (fderiv ℝ p))) from (hp.fderiv ℝ).fderiv ℝ)
  apply Subset.trans _ (subset_tsupport _)
  intro x hx he
  apply hx
  simp [D,he]

theorem cont_conv (hu : LocallyIntegrable u volume) (hp : Continuous p)
    (hc : HasCompactSupport p) : Continuous (conv p u) :=
  hc.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hu hp

private theorem swap (hu : LocallyIntegrable u volume) (hp : Continuous p)
    (hc : HasCompactSupport p) (hφ : Continuous φ) (ht : HasCompactSupport φ) :
    (∫ x, conv p u x * φ x) = ∫ y, u y * ∫ x, p (x-y) * φ x := by
  let K := (fun z : E × E => z.1 - z.2) '' (tsupport φ ×ˢ tsupport p)
  have hK : IsCompact K := (IsCompact.prod ht hc).image continuous_sub
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hp
  have hu' : Integrable (K.indicator u) volume :=
    (hu.integrableOn_isCompact hK).integrable_indicator hK.measurableSet
  have h₁ := (hφ.integrable_of_hasCompactSupport (μ := volume) ht).norm.mul_prod hu'.norm
  have h₂ : Integrable (fun z : E × E => u z.2 * (p (z.1-z.2) * φ z.1))
      (volume.prod volume) := by
    apply (h₁.mul_const B).mono'
    · exact hu.aestronglyMeasurable.comp_snd.mul
        (((hp.comp (continuous_fst.sub continuous_snd)).mul
          (hφ.comp continuous_fst)).aestronglyMeasurable)
    filter_upwards with z
    by_cases hz : φ z.1 = 0
    · simp [hz]
    have hb : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    by_cases hz' : p (z.1-z.2) = 0
    · simp only [hz',zero_mul,mul_zero,norm_zero]
      positivity
    have hmem : z.2 ∈ K := ⟨(z.1,z.1-z.2),⟨subset_tsupport φ hz,subset_tsupport p hz'⟩,
      sub_sub_cancel _ _⟩
    rw [indicator_of_mem hmem,norm_mul,norm_mul]
    calc
      _ = ‖φ z.1‖ * ‖u z.2‖ * ‖p (z.1-z.2)‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB _) (by positivity)
  unfold conv
  simp only [smul_eq_mul,← integral_mul_const,← integral_const_mul,mul_assoc]
  exact integral_integral_swap h₂

private theorem ibp (hp : ContDiff ℝ ∞ p) (hφ : ContDiff ℝ ∞ φ)
    (ht : HasCompactSupport φ) (a : E) :
    (∫ x, fderiv ℝ p x a * φ x) = -∫ x, p x * fderiv ℝ φ x a := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (v := a) (f := p) (g := φ)
    ((((contDiff_infty_iff_fderiv.mp hp).2.continuous.clm_apply continuous_const).mul
      hφ.continuous).integrable_of_hasCompactSupport ht.mul_left)
    ((hp.continuous.mul ((contDiff_infty_iff_fderiv.mp hφ).2.continuous.clm_apply
      continuous_const)).integrable_of_hasCompactSupport (ht.fderiv_apply ℝ a).mul_left)
    ((hp.continuous.mul hφ.continuous).integrable_of_hasCompactSupport ht.mul_left)
    (fun x _ => (contDiff_infty_iff_fderiv.mp hp).1 x)
    (fun x _ => (contDiff_infty_iff_fderiv.mp hφ).1 x)
  rw [h,neg_neg]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem entry (hp : ContDiff ℝ ∞ p) (a b x : E) :
    fderiv ℝ (fun y => fderiv ℝ p y b) x a = D a b p x := by
  have h := (contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp hp).2).1 x
  have hd : HasFDerivAt (fun y => fderiv ℝ p y b) ((fderiv ℝ (fderiv ℝ p) x).flip b) x := by
    simpa using h.hasFDerivAt.clm_apply (hasFDerivAt_const b x)
  rw [hd.fderiv]
  rfl

private theorem ibp₂ (hp : ContDiff ℝ ∞ p) (hφ : ContDiff ℝ ∞ φ)
    (ht : HasCompactSupport φ) (a b : E) :
    (∫ x, D a b p x * φ x) = ∫ x, p x * D a b φ x := by
  have h := ibp ((contDiff_infty_iff_fderiv.mp hp).2.clm_apply
    (contDiff_const (c := b))) hφ ht a
  have h' := ibp hp ((contDiff_infty_iff_fderiv.mp hφ).2.clm_apply
    (contDiff_const (c := a))) (ht.fderiv_apply ℝ a) b
  have he (x : E) : D b a φ x = D a b φ x :=
    (contDiff_infty.mp hφ 2).contDiffAt.isSymmSndFDerivAt (by simp) b a
  simp only [entry hp] at h
  simp only [entry hφ,he] at h'
  rw [h,h',neg_neg]

theorem swap_even (hu : LocallyIntegrable u volume) (hp : Continuous p)
    (hc : HasCompactSupport p) (he : ∀ x, p (-x) = p x)
    (hφ : Continuous φ) (ht : HasCompactSupport φ) :
    (∫ x, conv p u x * φ x) = ∫ y, u y * conv p φ y := by
  rw [swap hu hp hc hφ ht]
  unfold conv
  congr 1
  funext y
  congr 1
  congr 1
  funext x
  rw [← he (x-y),neg_sub,smul_eq_mul,mul_comm]

theorem swap_D (hu : LocallyIntegrable u volume) (hp : ContDiff ℝ ∞ p)
    (hc : HasCompactSupport p) (he : ∀ x, p (-x) = p x)
    (hφ : ContDiff ℝ ∞ φ) (ht : HasCompactSupport φ) (a b : E) :
    (∫ x, conv (D a b p) u x * φ x) = ∫ y, u y * conv p (D a b φ) y := by
  rw [← swap_even hu hp.continuous hc he (smoothD hφ a b).continuous (compactD ht a b),
    swap hu (smoothD hp a b).continuous (compactD hc a b) hφ.continuous ht,
    swap hu hp.continuous hc (smoothD hφ a b).continuous (compactD ht a b)]
  congr 1
  funext y
  congr 1
  have ht' (x : E) : D a b (fun z => p (z-y)) x = D a b p (x-y) := by
    simpa only [one_smul,one_pow,one_mul,sub_eq_add_neg,D] using affine_hessian hp 1 (-y) x a b
  simp_rw [← ht']
  exact ibp₂ (p := fun z => p (z-y)) (hp.comp (contDiff_id.sub contDiff_const)) hφ ht a b

end PDEWeak.RoughPoisson.Mean
