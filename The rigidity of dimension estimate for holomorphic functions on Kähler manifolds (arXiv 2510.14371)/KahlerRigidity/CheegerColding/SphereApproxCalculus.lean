import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Calculus for spherical harmonics

The ordinary Laplacian commutes with constant directional derivatives.
We also record the product rules for centered linear forms and the squared radius.
-/

noncomputable section
set_option autoImplicit false

namespace KahlerRigidity.CheegerColding.SphereApprox

open Laplacian InnerProductSpace
open scoped ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f g : E → ℝ}

/-- A constant directional derivative. -/
def partialD (u : E) (f : E → ℝ) : E → ℝ := fun z => fderiv ℝ f z u

theorem partialD_smooth (u : E) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (partialD u f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem partialD_two (u v z : E) (hf : ContDiff ℝ ∞ f) :
    partialD u (partialD v f) z = fderiv ℝ (fderiv ℝ f) z u v := by
  unfold partialD
  rw [fderiv_clm_apply ((hf.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) z) (differentiableAt_const _)]
  simp

private theorem partialD_comm (u v : E) (hf : ContDiff ℝ ∞ f) :
    partialD u (partialD v f) = partialD v (partialD u f) := by
  funext z
  rw [partialD_two u v z hf, partialD_two v u z hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by
    simp
    exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) u v

variable [FiniteDimensional ℝ E]

private theorem lap_sum (hf : ContDiff ℝ ∞ f) :
    Δ f = ∑ i, partialD (stdOrthonormalBasis ℝ E i) (partialD (stdOrthonormalBasis ℝ E i) f) := by
  funext z
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [partialD_two _ _ _ hf, iteratedFDeriv_two_apply]
  rfl

theorem partialD_harmonic (u : E) (hf : ContDiff ℝ ∞ f) (hh : Δ f = 0) :
    Δ (partialD u f) = 0 := by
  let b := stdOrthonormalBasis ℝ E
  have hswap (i) : partialD (b i) (partialD (b i) (partialD u f)) =
      partialD u (partialD (b i) (partialD (b i) f)) := by
    rw [partialD_comm (b i) u hf, partialD_comm (b i) u (partialD_smooth (b i) hf)]
  have h : Δ (partialD u f) = partialD u (Δ f) := by
    rw [lap_sum (partialD_smooth u hf), lap_sum hf]
    funext z
    rw [Finset.sum_apply]
    simp_rw [show ∀ i, partialD (stdOrthonormalBasis ℝ E i)
      (partialD (stdOrthonormalBasis ℝ E i) (partialD u f)) =
      partialD u (partialD (b i) (partialD (b i) f)) from hswap]
    change (∑ i, fderiv ℝ (partialD (b i) (partialD (b i) f)) z u) =
      fderiv ℝ (∑ i, partialD (b i) (partialD (b i) f)) z u
    rw [fderiv_sum (fun i _ => (partialD_smooth (b i)
      (partialD_smooth (b i) hf)).differentiable (by simp) z)]
    simp
  rw [h, hh]
  funext z
  simp [partialD]

omit [FiniteDimensional ℝ E] in
private theorem partialD_mul (u : E) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    partialD u (f * g) = f * partialD u g + g * partialD u f := by
  funext z
  unfold partialD
  rw [fderiv_mul (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  simp

omit [FiniteDimensional ℝ E] in
private theorem partialD_add (u : E) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    partialD u (f + g) = partialD u f + partialD u g := by
  funext z
  unfold partialD
  rw [fderiv_add (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  simp

private theorem lap_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : E) :
    Δ (f * g) z = f z * Δ g z + g z * Δ f z +
      2 * ∑ i, partialD (stdOrthonormalBasis ℝ E i) f z *
        partialD (stdOrthonormalBasis ℝ E i) g z := by
  rw [lap_sum (f := f * g) (hf.mul hg), lap_sum hg, lap_sum hf]
  simp only [Finset.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let u := stdOrthonormalBasis ℝ E i
  rw [partialD_mul u hf hg,
    partialD_add (f := f * partialD u g) (g := g * partialD u f) u
      (hf.mul (partialD_smooth u hg)) (hg.mul (partialD_smooth u hf)),
    partialD_mul u hf (partialD_smooth u hg), partialD_mul u hg (partialD_smooth u hf)]
  simp only [Pi.add_apply, Pi.mul_apply, u]
  ring

/-- A linear coordinate centered at the pole. -/
def coord (o u : E) : E → ℝ := fun z => ⟪z - o, u⟫

/-- Squared distance from the pole. -/
def quad (o : E) : E → ℝ := fun z => ‖z - o‖ ^ 2

omit [FiniteDimensional ℝ E] in
theorem coord_smooth (o u : E) : ContDiff ℝ ∞ (coord o u) :=
  (contDiff_id.sub contDiff_const).inner ℝ contDiff_const

omit [FiniteDimensional ℝ E] in
theorem quad_smooth (o : E) : ContDiff ℝ ∞ (quad o) :=
  (contDiff_id.sub contDiff_const).norm_sq ℝ

omit [FiniteDimensional ℝ E] in
private theorem coord_deriv (o u v : E) :
    partialD v (coord o u) = fun _ => ⟪v, u⟫ := by
  funext z
  unfold partialD coord
  rw [fderiv_inner_apply ℝ (hasFDerivAt_sub_const o).differentiableAt
    (differentiableAt_const _), (hasFDerivAt_sub_const o).fderiv]
  simp

omit [FiniteDimensional ℝ E] in
private theorem quad_deriv (o v : E) : partialD v (quad o) = (2 : ℝ) • coord o v := by
  funext z
  unfold partialD quad
  rw [(hasFDerivAt_sub_const o).norm_sq.fderiv]
  change 2 • ⟪z-o, v⟫ = (2 : ℝ) * ⟪z-o, v⟫
  rw [two_smul, two_mul]

private theorem contraction (f : E → ℝ) (z u : E) :
    ∑ i, ⟪stdOrthonormalBasis ℝ E i, u⟫ * partialD (stdOrthonormalBasis ℝ E i) f z =
      partialD u f z := by
  have h := congrArg (fderiv ℝ f z) ((stdOrthonormalBasis ℝ E).sum_repr' u)
  simpa [partialD, map_sum, smul_eq_mul] using h

private theorem coord_lap (o u : E) : Δ (coord o u) = 0 := by
  rw [lap_sum (coord_smooth o u)]
  funext z
  simp only [Finset.sum_apply, coord_deriv]
  simp [partialD]

theorem quad_lap (o z : E) : Δ (quad o) z = 2 * Module.finrank ℝ E := by
  have h (v : E) : partialD v (partialD v (quad o)) z = 2 * ⟪v,v⟫ := by
    rw [quad_deriv]
    have he : partialD v ((2 : ℝ) • coord o v) = (2 : ℝ) • partialD v (coord o v) := by
      funext y
      unfold partialD
      rw [fderiv_const_smul ((coord_smooth o v).differentiable (by simp) y)]
      rfl
    rw [he, coord_deriv]
    rfl
  rw [lap_sum (quad_smooth o), Finset.sum_apply]
  simp only [h, real_inner_self_eq_norm_sq, (stdOrthonormalBasis ℝ E).orthonormal.1,
    one_pow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem coord_lap_mul (o u z : E) (hf : ContDiff ℝ ∞ f) (hh : Δ f = 0) :
    Δ (coord o u * f) z = 2 * partialD u f z := by
  rw [lap_mul (coord_smooth o u) hf, hh, coord_lap]
  simp only [coord_deriv, Pi.zero_apply, mul_zero, zero_add, contraction]

theorem quad_lap_mul (o z : E) (hf : ContDiff ℝ ∞ f) (hh : Δ f = 0) :
    Δ (quad o * f) z = 2 * (Module.finrank ℝ E : ℝ) * f z + 4 * partialD (z-o) f z := by
  rw [lap_mul (quad_smooth o) hf, hh, quad_lap]
  simp only [quad_deriv, Pi.zero_apply, mul_zero, zero_add, Pi.smul_apply, smul_eq_mul,
    coord, real_inner_comm _ (z-o), mul_assoc, ← Finset.mul_sum, contraction]
  ring

end KahlerRigidity.CheegerColding.SphereApprox
