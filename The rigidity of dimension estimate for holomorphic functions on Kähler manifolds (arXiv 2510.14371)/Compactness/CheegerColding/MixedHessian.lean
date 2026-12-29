/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0. See licenses/PoincareLib-LICENSE.txt
and licenses/PoincareLib-NOTICE.txt.
Adapted from PoincareConjecture revision 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/ScalarOperators/Hessian/Norm.lean.
The Hilbert norm estimate below allows distinct tangent vectors.
-/
import CheegerColding.HarmonicDefect

/-!
# Mixed Hessian bounds and derivatives of gradient pairings
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate
open scoped InnerProductSpace

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}
  {D : LeviCivitaData g} {j : ℕ} {x : X} {u : Fin j → X → ℝ} {L : ℝ}

private theorem mixed_linear_bound
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (L : E →L[ℝ] E) (b : OrthonormalBasis ι ℝ E) (v w : E) :
    |⟪L v, w⟫_ℝ| ≤
      Real.sqrt (∑ i, ⟪L (b i), L (b i)⟫_ℝ) * ‖v‖ * ‖w‖ := by
  have hexp : ⟪L v, w⟫_ℝ = ∑ i, ⟪b i, v⟫_ℝ * ⟪L (b i), w⟫_ℝ := by
    have h := congrArg (fun a => ⟪L a, w⟫_ℝ) (b.sum_repr' v)
    simpa only [map_sum, map_smul, sum_inner, real_inner_smul_left] using h.symm
  have hparseval : (∑ i, ⟪b i, v⟫_ℝ ^ 2) = ⟪v, v⟫_ℝ := by
    simpa only [Real.norm_eq_abs, sq_abs, real_inner_self_eq_norm_sq] using
      b.sum_sq_norm_inner_right v
  have hupper : (∑ i, ⟪L (b i), w⟫_ℝ ^ 2) ≤
      (∑ i, ⟪L (b i), L (b i)⟫_ℝ) * ⟪w, w⟫_ℝ := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    simpa only [← pow_two] using real_inner_mul_inner_self_le (L (b i)) w
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => ⟪b i, v⟫_ℝ) (fun i => ⟪L (b i), w⟫_ℝ)
  rw [← hexp, hparseval] at hcs
  have hbound := hcs.trans (mul_le_mul_of_nonneg_left hupper real_inner_self_nonneg)
  have hsum : 0 ≤ ∑ i, ⟪L (b i), L (b i)⟫_ℝ :=
    Finset.sum_nonneg fun _ _ => real_inner_self_nonneg
  have hsqrt := Real.sq_sqrt hsum
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,mul_pow,hsqrt]
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq w] at hbound
  exact hbound.trans_eq (by ring)

theorem mixed_hessian_bound (D : LeviCivitaData g) {f : X → ℝ}
    (hf : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ f)
    (v w : TangentSpace (𝓡 (m+1)) x) :
    |D.hessian f x v w| ≤ Real.sqrt (hessianSq D f x) * g.tangentNorm x v * g.tangentNorm x w := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  unfold hessianSq
  simp_rw [D.sum_hessian_sq_eq_inner_connection_gradient (hf x)]
  rw [D.hessian_eq_inner_connection_gradient (hf x)]
  exact mixed_linear_bound (D.connection (D.gradient f) x) (g.orthonormalBasis x) v w

theorem derivative_pairing (D : LeviCivitaData g) {f h l : X → ℝ}
    (hf : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ f) (hh : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ h)
    (x : X) :
    mvfderiv (𝓡 (m+1)) (fun y => g.inner y (D.gradient f y) (D.gradient h y)) x
      (D.gradient l x) =
    D.hessian f x (D.gradient l x) (D.gradient h x) +
      D.hessian h x (D.gradient l x) (D.gradient f x) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have ha := D.metricCompatible.mvfderiv_inner_eq (D.gradient l)
    ((D.contMDiffAt_gradient (hf x)).mdifferentiableAt (by simp))
    ((D.contMDiffAt_gradient (hh x)).mdifferentiableAt (by simp))
  rw [D.hessian_eq_inner_connection_gradient (hf x),D.hessian_eq_inner_connection_gradient (hh x),
    g.symm x (D.connection (D.gradient h) x (D.gradient l x)) (D.gradient f x)]
  exact ha

end CheegerColding
