/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0. See licenses/PoincareLib-LICENSE.txt
and licenses/PoincareLib-NOTICE.txt.
Adapted from PoincareConjecture revision 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/ScalarOperators/Hessian/Norm.lean.
The Hilbert norm inequality is used for the shifted covariant derivative.
-/
import CheegerColding.BochnerBall

/-!
# The squared norm of Hess F + g

The trace term is linear in the Laplacian. This sign corresponds to
the positive torsion function solving the equation with negative
right-hand side.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open GradientEstimate
open scoped InnerProductSpace

private theorem abs_inner_linearMap_self_le_hilbert
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (L : E →L[ℝ] E) (b : OrthonormalBasis ι ℝ E) (v : E) :
    |⟪L v, v⟫_ℝ| ≤
      Real.sqrt (∑ i, ⟪L (b i), L (b i)⟫_ℝ) * ⟪v, v⟫_ℝ := by
  have hexp : ⟪L v, v⟫_ℝ = ∑ i, ⟪b i, v⟫_ℝ * ⟪L (b i), v⟫_ℝ := by
    have h := congrArg (fun w => ⟪L w, v⟫_ℝ) (b.sum_repr' v)
    simpa only [map_sum, map_smul, sum_inner, real_inner_smul_left] using h.symm
  have hparseval : (∑ i, ⟪b i, v⟫_ℝ ^ 2) = ⟪v, v⟫_ℝ := by
    simpa only [Real.norm_eq_abs, sq_abs, real_inner_self_eq_norm_sq] using
      b.sum_sq_norm_inner_right v
  have hupper : (∑ i, ⟪L (b i), v⟫_ℝ ^ 2) ≤
      (∑ i, ⟪L (b i), L (b i)⟫_ℝ) * ⟪v, v⟫_ℝ := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    simpa only [← pow_two] using real_inner_mul_inner_self_le (L (b i)) v
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => ⟪b i, v⟫_ℝ) (fun i => ⟪L (b i), v⟫_ℝ)
  rw [← hexp, hparseval] at hcs
  have hbound := hcs.trans (mul_le_mul_of_nonneg_left hupper real_inner_self_nonneg)
  have hsum : 0 ≤ ∑ i, ⟪L (b i), L (b i)⟫_ℝ :=
    Finset.sum_nonneg fun _ _ => real_inner_self_nonneg
  have hsqrt := Real.sq_sqrt hsum
  have hnonneg : 0 ≤ Real.sqrt (∑ i, ⟪L (b i), L (b i)⟫_ℝ) * ⟪v, v⟫_ℝ :=
    mul_nonneg (Real.sqrt_nonneg _) real_inner_self_nonneg
  apply (sq_le_sq₀ (abs_nonneg _) hnonneg).mp
  rw [sq_abs, mul_pow, hsqrt]
  nlinarith only [hbound]

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

def coneHessianSq (D : LeviCivitaData g) (F : X → ℝ) (x : X) : ℝ :=
  let b := g.orthonormalBasis x
  let L := D.connection (D.gradient F) x
  ∑ i, g.inner x (L (b i) + b i) (L (b i) + b i)

theorem coneHessianSq_nonneg (D : LeviCivitaData g) (F : X → ℝ) (x : X) :
    0 ≤ coneHessianSq D F x := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hn (v : TangentSpace (𝓡 (m+1)) x) : 0 ≤ g.inner x v v := real_inner_self_nonneg (x := v)
  exact Finset.sum_nonneg fun _ _ => hn _

theorem coneHessianSq_eq (D : LeviCivitaData g) {F : X → ℝ} {x : X}
    (hF : ContMDiffAt (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ F x) :
    coneHessianSq D F x = hessianSq D F x + 2*D.laplacian F x + ((m:ℝ)+1) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  let L := D.connection (D.gradient F) x
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 (m+1)) x) = m+1 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+1))) = m+1
    simp
  have he (i : Fin (Module.finrank ℝ (TangentSpace (𝓡 (m+1)) x))) : g.inner x (L (b i) + b i) (L (b i) + b i) =
      g.inner x (L (b i)) (L (b i)) + 2*g.inner x (L (b i)) (b i) + 1 := by
    have hi : g.inner x (b i) (b i) = 1 := by
      change inner ℝ (b i) (b i) = 1
      rw [real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,one_pow]
    simp only [map_add,add_apply,hi]
    rw [g.symm x (b i) (L (b i))]
    ring
  unfold hessianSq
  rw [D.laplacian_eq_sum_inner_connection_gradient hF]
  simp_rw [D.sum_hessian_sq_eq_inner_connection_gradient hF]
  change (∑ i, g.inner x (L (b i) + b i) (L (b i) + b i)) = _
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,hdim,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one]
  rfl

theorem continuous_coneHessianSq (D : LeviCivitaData g) {F : X → ℝ}
    (hF : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ F) : Continuous (coneHessianSq D F) := by
  rw [show coneHessianSq D F = fun x => hessianSq D F x + 2*D.laplacian F x + ((m:ℝ)+1)
    from funext fun x => coneHessianSq_eq D (hF x)]
  exact ((D.contMDiff_hessian_normSq hF).continuous.add
    (continuous_const.mul (D.continuous_laplacian hF))).add continuous_const

theorem abs_hessian_add_metric_le (D : LeviCivitaData g) {F : X → ℝ} {x : X}
    (hF : ContMDiffAt (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ F x) (v : TangentSpace (𝓡 (m+1)) x) :
    |D.hessian F x v v + g.inner x v v| ≤ Real.sqrt (coneHessianSq D F x) * g.inner x v v := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [D.hessian_eq_inner_connection_gradient hF,← add_apply,← map_add]
  exact abs_inner_linearMap_self_le_hilbert (D.connection (D.gradient F) x +
    ContinuousLinearMap.id ℝ _) (g.orthonormalBasis x) v

end CheegerColding