import InteriorCMA.SphericalComparison
import InteriorCMA.ClassicalMixed
import InteriorCMA.Smooth

/-!
# The Green average and spherical differentiation

We first differentiate the mean on a sphere of signed radius. Applying
the unit ball flux identity to a translated dilation gives its radial
derivative, with the factor equal to the real dimension. Integrating in
the radius yields the trace formula in complex coordinates.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Metric Set Filter MeasureTheory Laplacian
open scoped Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
noncomputable section
namespace InteriorCMA
namespace SphereDerivative
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {u : E → ℝ} {c r : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem affine_hessian (hp : ContDiff ℝ 2 u) (c : ℝ) (z y a b : E) :
    fderiv ℝ (fderiv ℝ (fun w => u (c • w + z))) y a b =
      c^2 * fderiv ℝ (fderiv ℝ u) (c • y + z) a b := by
  let T (w : E) := c • w + z
  have hT (w : E) : HasFDerivAt T (c • ContinuousLinearMap.id ℝ E) w :=
    ((hasFDerivAt_id w).const_smul c).add_const z
  have hd := hp.differentiable (by norm_num)
  have hc := (hp.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have he : fderiv ℝ (fun w => u (c • w + z)) = c • ((fderiv ℝ u) ∘ T) := by
    ext w v
    change fderiv ℝ (u ∘ T) w v = _
    rw [((hd (T w)).hasFDerivAt.comp w (hT w)).fderiv]
    simp
  have hf := (((hc (T y)).hasFDerivAt.comp y (hT y))).const_smul c
  rw [he, hf.fderiv]
  simp [T, sq, mul_assoc]

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem affine_laplacian (hp : ContDiff ℝ 2 u) (c : ℝ) (z y : E) :
    (Δ fun w => u (c • w + z)) y = c^2 * (Δ u) (c • y + z) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply, affine_hessian hp, Finset.mul_sum]

def mean (u : E → ℝ) (x : E) (s : ℝ) :=
  ⨍ θ : sphere (0:E) 1, u (s • (θ:E) + x) ∂(volume : Measure E).toSphere

omit [Nontrivial E] in
theorem differentiate (hu : ContDiff ℝ 2 u) (x : E) (s : ℝ) :
    HasDerivAt (mean u x)
      (⨍ θ : sphere (0:E) 1, fderiv ℝ u (s • (θ:E) + x) (θ:E)
        ∂(volume : Measure E).toSphere) s := by
  let μ := (volume : Measure E).toSphere
  let F (s : ℝ) (θ : sphere (0:E) 1) := u (s • (θ:E) + x)
  let D (s : ℝ) (θ : sphere (0:E) 1) := fderiv ℝ u (s • (θ:E) + x) (θ:E)
  have hc := hu.continuous
  have hd := hu.continuous_fderiv (by norm_num)
  have hF (r : ℝ) : Integrable (F r) μ := by
    have hh : Continuous (F r) := by unfold F; fun_prop
    exact hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hD : Continuous D.uncurry := by unfold D Function.uncurry; fun_prop
  obtain ⟨K,hK⟩ := ((isCompact_closedBall s 1).prod isCompact_univ).exists_bound_of_continuousOn
    hD.continuousOn
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := D) (bound := fun _ => K)
    (closedBall_mem_nhds s zero_lt_one)
    (.of_forall fun r => (hF r).aestronglyMeasurable) (hF s)
    (show Continuous (D s) by unfold D; fun_prop).aestronglyMeasurable
    (.of_forall fun θ r hr => hK (r,θ) ⟨hr,mem_univ _⟩)
    (integrable_const _)
    (.of_forall fun θ r _ => by
      have hp : HasDerivAt (fun a : ℝ => a • (θ:E) + x) (θ:E) r := by
        simpa using ((hasDerivAt_id r).smul_const (θ:E)).add_const x
      exact ((hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt r hp))
  unfold mean
  simp only [average_eq,smul_eq_mul]
  exact h.2.const_mul (μ.real univ)⁻¹

variable (flux : ∀ f : E → ℝ, ContDiff ℝ 2 f →
    (⨍ y in closedBall (0:E) 1, Δ f y) =
      (Module.finrank ℝ E : ℝ) * ⨍ θ : sphere (0:E) 1,
        fderiv ℝ f (θ:E) (θ:E) ∂(volume : Measure E).toSphere)

include flux in
theorem derivative (hu : ContDiff ℝ 2 u) (x : E) (hr : r ≠ 0) :
    HasDerivAt (mean u x)
      (r * ballMean (Δ u) r x / (Module.finrank ℝ E:ℝ)) r := by
  let T (y : E) := r • y + x
  have ht : ContDiff ℝ 2 T := by unfold T; fun_prop
  have h := flux (fun y => u (r • y + x)) (hu.comp ht)
  have heq (y : E) :
      fderiv ℝ (fun w => u (r • w + x)) y y = r * fderiv ℝ u (r • y + x) y := by
    have hT : HasFDerivAt T (r • ContinuousLinearMap.id ℝ E) y :=
      ((hasFDerivAt_id y).const_smul r).add_const x
    change fderiv ℝ (u ∘ T) y y = _
    rw [((hu.differentiable (by norm_num) _).hasFDerivAt.comp y hT).fderiv]
    simp [T]
  simp only [affine_laplacian hu,heq,average_eq,smul_eq_mul,integral_const_mul] at h
  convert differentiate hu x r using 1
  unfold ballMean
  simp only [add_comm x,average_eq,smul_eq_mul]
  have hp : 0 < (Module.finrank ℝ E : ℝ) := by exact_mod_cast Module.finrank_pos
  apply (div_eq_iff hp.ne').mpr
  apply mul_left_cancel₀ hr
  convert h using 1 <;> ring
end SphereDerivative
end InteriorCMA
