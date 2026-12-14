import KahlerRigidity.CheegerColding.SphereApproxCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Multiplying a spherical harmonic by a linear coordinate

A directional derivative lowers the homogeneous degree by one.
Subtracting its product with a suitable multiple of the squared radius
produces a harmonic function of degree one higher.
-/

noncomputable section
set_option autoImplicit false

namespace KahlerRigidity.CheegerColding.SphereApprox

open Laplacian InnerProductSpace
open scoped ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ} {o : E} {d : ℕ}

/-- Smooth harmonic functions homogeneous about the specified pole. -/
structure Mode (o : E) (d : ℕ) (f : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  harmonic : Δ f = 0
  scale : ∀ (z : E) (t : ℝ), f (o + t • (z - o)) = t^d * f z

omit [FiniteDimensional ℝ E] in
theorem smooth_two (hf : ContDiff ℝ ∞ f) (z : E) : ContDiffAt ℝ 2 f z :=
  (hf.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).contDiffAt

theorem Mode.constant (o : E) (c : ℝ) : Mode o 0 (fun _ => c) :=
  ⟨contDiff_const, laplacian_const, by simp⟩

private theorem Mode.euler (hf : Mode o d f) (z : E) :
    partialD (z-o) f z = d * f z := by
  let l : ℝ → E := fun t => o + t • (z-o)
  have hl : HasDerivAt l (z-o) 1 := by
    simpa only [l, one_smul] using (((hasDerivAt_id' (1 : ℝ)).smul_const (z-o)).const_add o)
  have he := ((hf.smooth.differentiable (by simp) (l 1)).hasFDerivAt.comp_hasDerivAt 1 hl)
  have hs : f ∘ l = fun t => t ^ d * f z := funext (hf.scale z)
  rw [hs] at he
  have h := he.unique ((hasDerivAt_pow d (1 : ℝ)).mul_const (f z))
  simpa [partialD, l, add_comm o] using h

theorem Mode.lower (hf : Mode o (d+1) f) (u : E) : Mode o d (partialD u f) := by
  have hc := partialD_smooth u hf.smooth
  refine ⟨hc, partialD_harmonic u hf.smooth hf.harmonic, ?_⟩
  intro z
  apply funext_iff.mp
  apply Continuous.ext_on (dense_compl_singleton (0 : ℝ))
  · exact hc.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  · exact (continuous_id.pow d).mul continuous_const
  intro t ht
  have ht' : t ≠ 0 := ht
  let l : E → E := fun y => o + t • (y-o)
  have hl : HasFDerivAt l (t • ContinuousLinearMap.id ℝ E) z :=
    ((hasFDerivAt_sub_const o).const_smul t).const_add o
  have he := (hf.smooth.differentiable (by simp) (l z)).hasFDerivAt.comp z hl
  have hs : f ∘ l = (t^(d+1)) • f := funext fun y => hf.scale y t
  rw [hs] at he
  have h := congrArg (fun L : E →L[ℝ] ℝ => L u)
    (he.unique (((hf.smooth.differentiable (by simp) z).hasFDerivAt).const_smul (t^(d+1))))
  change partialD u f (l z) = t^d * partialD u f z
  apply mul_left_cancel₀ ht'
  simpa only [partialD, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, pow_succ', mul_assoc] using h

omit [FiniteDimensional ℝ E] in
private theorem coord_scale (o u z : E) (t : ℝ) :
    coord o u (o + t • (z - o)) = t * coord o u z := by
  simp [coord, real_inner_smul_left]

omit [FiniteDimensional ℝ E] in
private theorem quad_scale (o z : E) (t : ℝ) :
    quad o (o + t • (z - o)) = t^2 * quad o z := by
  simp [quad, norm_smul, mul_pow, Real.norm_eq_abs]

theorem Mode.coord_zero (hf : Mode o 0 f) (u : E) : Mode o 1 (coord o u * f) := by
  refine ⟨(coord_smooth o u).mul hf.smooth, ?_, ?_⟩
  · have hconst : f = fun _ => f o := by
      funext y
      simpa using (hf.scale y 0).symm
    funext z
    rw [coord_lap_mul o u z hf.smooth hf.harmonic, hconst]
    simp [partialD]
  · intro z t
    simp only [Pi.mul_apply, coord_scale, hf.scale, pow_zero, pow_one]
    ring

/-- The harmonic part of highest degree in the product of a linear form
and a nonconstant homogeneous harmonic function. -/
theorem Mode.raise [Nontrivial E] (hf : Mode o (d+1) f) (u : E) :
    Mode o (d+2) (coord o u * f -
      (((Module.finrank ℝ E : ℝ) + 2 * d)⁻¹) • (quad o * partialD u f)) := by
  let c := ((Module.finrank ℝ E : ℝ) + 2 * d)⁻¹
  have hd := hf.lower u
  have h₁ : ContDiff ℝ ∞ (coord o u * f) := (coord_smooth o u).mul hf.smooth
  have h₂ : ContDiff ℝ ∞ (quad o * partialD u f) := (quad_smooth o).mul hd.smooth
  have h₃ : ContDiff ℝ ∞ (c • (quad o * partialD u f)) := contDiff_const.smul h₂
  refine ⟨h₁.sub h₃, ?_, ?_⟩
  · funext z
    rw [(smooth_two h₁ z).laplacian_sub (smooth_two h₃ z), laplacian_smul c (smooth_two h₂ z),
      coord_lap_mul o u z hf.smooth hf.harmonic, quad_lap_mul o z hd.smooth hd.harmonic,
      hd.euler, Pi.zero_apply, smul_eq_mul]
    have hm : 0 < (Module.finrank ℝ E : ℝ) := by exact_mod_cast Module.finrank_pos
    have hn : (Module.finrank ℝ E : ℝ) + 2 * d ≠ 0 := by positivity
    unfold c
    field_simp
    ring
  · intro z t
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coord_scale, quad_scale,
      hf.scale, hd.scale, pow_succ]
    ring

end KahlerRigidity.CheegerColding.SphereApprox
