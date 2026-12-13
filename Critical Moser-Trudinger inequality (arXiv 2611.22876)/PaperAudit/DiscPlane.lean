import KEBall.DiscPolynomialCalculus
import KEBall.DirichletUnitaryHessian
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Reflections and quadratic barriers in the moving plane argument on the disc. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open KEBall Filter InnerProductSpace Metric Set
open scoped ContDiff Laplacian Topology RealInnerProductSpace

noncomputable section
namespace PaperAudit.Disc

variable {e : E 1} {t : ℝ}

def height (e : E 1) (t : ℝ) (x : E 1) : ℝ := ⟪e, x⟫ - t

def mirror (e : E 1) (t : ℝ) (x : E 1) : E 1 :=
  x - (2 * height e t x) • e

theorem height_smooth (e : E 1) (t : ℝ) : ContDiff ℝ ∞ (height e t) :=
  (innerSL ℝ e).contDiff.sub contDiff_const

theorem mirror_smooth (e : E 1) (t : ℝ) : ContDiff ℝ ∞ (mirror e t) :=
  contDiff_id.sub ((contDiff_const.mul (height_smooth e t)).smul contDiff_const)

theorem mirror_norm (he : ‖e‖ = 1) (t : ℝ) (x : E 1) :
    ‖mirror e t x‖ ^ 2 = ‖x‖ ^ 2 - 4 * t * height e t x := by
  rw [mirror, norm_sub_sq_real, real_inner_smul_right, real_inner_comm e x,
    norm_smul, he]
  simp only [mul_one, Real.norm_eq_abs, sq_abs]
  unfold height
  ring

theorem mirror_inside (he : ‖e‖ = 1) (ht : 0 ≤ t)
    {x : E 1} (hx : x ∈ unitBall 1) (hd : 0 ≤ height e t x) :
    mirror e t x ∈ unitBall 1 := by
  have h := mirror_norm he t x
  rw [unitBall, mem_ball_zero_iff] at hx ⊢
  nlinarith [mul_nonneg ht hd, norm_nonneg x]

theorem mirror_affine (he : ‖e‖ = 1) (t : ℝ) (x : E 1) :
    mirror e t x =
      (2 * t) • e + (Submodule.span ℝ {e})ᗮ.reflection x := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [he, RCLike.ofReal_one, one_pow, div_one, two_smul, mirror, height]
  module

theorem mirror_laplacian (he : ‖e‖ = 1) (u : E 1 → ℝ) (t : ℝ) (x : E 1) :
    Δ (u ∘ mirror e t) x = Δ u (mirror e t x) := by
  let R := (Submodule.span ℝ {e})ᗮ.reflection
  let v : E 1 → ℝ := fun y => u ((2 * t) • e + y)
  have hf : u ∘ mirror e t = v ∘ R := by
    funext y
    simp only [Function.comp_apply, mirror_affine he, v, R]
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hR : Δ (v ∘ R) x = Δ v (R x) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
      laplacian_eq_iteratedFDeriv_orthonormalBasis v (b.map R)]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      OrthonormalBasis.map_apply, realHessian] using
      realHessian_comp_linearIsometryEquiv v R x (b i) (b i)
  rw [hf, hR, mirror_affine he, laplacian_eq_iteratedFDeriv_orthonormalBasis v b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  simp only [v, R, iteratedFDeriv_comp_add_left]

theorem height_square_laplacian (he : ‖e‖ = 1) (t : ℝ) (x : E 1) :
    Δ (fun y => height e t y ^ 2) x = 2 := by
  let l := innerSL ℝ e
  have h1 (y : E 1) : HasFDerivAt (height e t) l y :=
    l.hasFDerivAt.sub_const t
  have h2 : fderiv ℝ (fun y => height e t y ^ 2) =
      fun y => (2 * height e t y) • l := by
    funext y
    simpa using ((h1 y).pow 2).fderiv
  have h3 := (((h1 x).const_mul (2 : ℝ)).smul_const l).fderiv
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  calc
    _ = ∑ i, (2 : ℝ) * (⟪e, b i⟫ * ⟪b i, e⟫) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h2, h3]
      change (2 * ⟪e, b i⟫) * ⟪e, b i⟫ = _
      rw [real_inner_comm (b i) e, mul_assoc]
    _ = 2 := by rw [← Finset.mul_sum, b.sum_inner_mul_inner, real_inner_self_eq_norm_sq, he]; norm_num

theorem laplacian_le_at_max {f : E 1 → ℝ} {x : E 1}
    (hf : ContDiff ℝ ∞ f) (hm : IsLocalMax f x) : Δ f x ≤ 0 := by
  rw [BrezisMerle.laplacian_eq_realHessian_disc]
  exact add_nonpos (realHessian_nonpos_of_isLocalMax hf.contDiffAt hm _)
    (realHessian_nonpos_of_isLocalMax hf.contDiffAt hm _)

end PaperAudit.Disc
