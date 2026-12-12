import CriticalMT.GapLayer
import CriticalMT.GapMixed
import KEBall.BedfordTaylorTruncationLocality

/-!
# Monotonicity of the gap against a mixed Bedford–Taylor product

Take `max(u,v-t)` and keep the other factors fixed. On the two strict
layers the mixed measures compare by locality. The total cutoff mass is
unchanged, giving a comparison of superlevels that can be integrated in `t`.
-/

set_option autoImplicit false

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions Topology

namespace CriticalMT

open KEBall.BedfordTaylor
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocallyBoundedPshOn)

variable {n k : ℕ} {Ω : Opens (ComplexModel n)}

/-- Moving the first factor from `u` to `v` decreases the integral of
the nonnegative gap `v-u`. -/
theorem integral_gap_mono
    {u v : ComplexModel n → ℝ} (hu : IsLocallyBoundedPshOn Ω u)
    (hv : IsLocallyBoundedPshOn Ω v)
    {w : Fin k → ComplexModel n → ℝ} (hw : ∀ i, IsLocallyBoundedPshOn Ω (w i))
    {K : Set (ComplexModel n)} (_hK : IsCompact K) (_hKΩ : K ⊆ Ω)
    (he : EqOn u v (Ω \ K)) (hle : ∀ x ∈ Ω, u x ≤ v x)
    (huc : ContinuousOn u Ω) (hvc : ContinuousOn v Ω)
    (χ : 𝓓(Ω, ℝ)) (hχ : ∀ x ∈ K, (χ : ComplexModel n → ℝ) =ᶠ[𝓝 x] 1)
    (hχnonneg : ∀ x ∈ Ω, 0 ≤ χ x) (I : CoordinateTuple n (k + 1)) :
    (∫ x : Ω, χ x * v x ∂diagonalMeasure (mixedProduct_positive (locallyBoundedPsh_cons hv hw)) I) -
    (∫ x : Ω, χ x * u x ∂diagonalMeasure (mixedProduct_positive (locallyBoundedPsh_cons hv hw)) I) ≤
    (∫ x : Ω, χ x * v x ∂diagonalMeasure (mixedProduct_positive (locallyBoundedPsh_cons hu hw)) I) -
    (∫ x : Ω, χ x * u x ∂diagonalMeasure (mixedProduct_positive (locallyBoundedPsh_cons hu hw)) I) := by
  let μ := diagonalMeasure (mixedProduct_positive (locallyBoundedPsh_cons hu hw)) I
  let ν := diagonalMeasure (mixedProduct_positive (locallyBoundedPsh_cons hv hw)) I
  let : μ.Regular := diagonalMeasure_regular _ I
  let : ν.Regular := diagonalMeasure_regular _ I
  let f : Ω → ℝ := fun x => v x - u x
  have hf : Continuous f := hvc.domRestrict.sub huc.domRestrict
  have hfn (x : Ω) : 0 ≤ f x := sub_nonneg.mpr (hle x x.property)
  have hcut (x : Ω) (hx : 0 < f x) : χ x = 1 := by
    apply (hχ x _).eq_of_nhds
    by_contra hxK
    exact (sub_pos.mp hx).ne (he ⟨x.property, hxK⟩)
  have hfeq : (fun x : Ω => χ x * v x - χ x * u x) = f := by
    funext x
    rw [← mul_sub]
    rcases (hfn x).eq_or_lt with hx | hx
    · change χ x * f x = f x
      rw [← hx, mul_zero]
    · rw [hcut x hx, one_mul]
  have hfi (σ : Measure Ω) [σ.Regular] : Integrable f σ := by
    rw [← hfeq]
    exact (integrable_test_mul_psh hv σ χ).sub (integrable_test_mul_psh hu σ χ)
  have hχi (σ : Measure Ω) [σ.Regular] : Integrable (fun x : Ω => χ x) σ := by
    simpa only [mul_one] using integrable_test_mul_psh (locallyBoundedPsh_const 1) σ χ
  rw [← integral_sub (integrable_test_mul_psh hv ν χ) (integrable_test_mul_psh hu ν χ),
    ← integral_sub (integrable_test_mul_psh hv μ χ) (integrable_test_mul_psh hu μ χ), hfeq]
  apply gap_layer_comparison hf.measurable hfn (hfi μ) (hfi ν)
    (fun x : Ω => hχnonneg x x.property) (hχi μ) hcut
  intro t ht
  let r := fun x => max (u x) (v x + -t)
  have hr : IsLocallyBoundedPshOn Ω r :=
    locallyBoundedPsh_max hu (locallyBoundedPsh_add_const hv (-t))
  let ρ := diagonalMeasure (mixedProduct_positive (locallyBoundedPsh_cons hr hw)) I
  let : ρ.Regular := diagonalMeasure_regular _ I
  have hrlo (x : ComplexModel n) (hx : v x - u x < t) : r x = u x :=
    max_eq_left (by linarith)
  have hre (x : ComplexModel n) (hx : x ∈ (Ω : Set (ComplexModel n)) \ K) : r x = u x :=
    hrlo x (by rw [he hx, sub_self]; exact ht)
  refine ⟨ρ, hχi ρ, ?_, ?_, ?_⟩
  · apply le_antisymm
    · apply mixed_first_le_on_cutoff hr hu (locallyBoundedPsh_const 0) hw _ χ hχ hχnonneg I
      exact fun x hx => by rw [hre x hx, add_zero]
    · apply mixed_first_le_on_cutoff hu hr (locallyBoundedPsh_const 0) hw _ χ hχ hχnonneg I
      exact fun x hx => by rw [hre x hx, add_zero]
  · apply mixed_first_le_on_open hu hr (locallyBoundedPsh_const 0) hw
      (isOpen_lt hf continuous_const) _ I
    exact fun x hx => by rw [hrlo x hx, add_zero]
  · apply mixed_first_le_on_open hv hr (locallyBoundedPsh_const (-t)) hw
      (isOpen_lt continuous_const hf) _ I
    intro x hx
    change t < v x - u x at hx
    exact max_eq_right (by linarith)

end CriticalMT
