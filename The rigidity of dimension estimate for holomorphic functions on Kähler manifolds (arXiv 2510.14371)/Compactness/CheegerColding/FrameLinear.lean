import CheegerColding.FluxFrame
import PoincareLib.Geometry.Riemannian.ScalarOperators.Linearity

/-!
# Linear combinations of harmonic coordinates

The common bounds on gradients and Hessians below do not depend
on the point where an inverse frame will be taken.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}
  {ι : Type*} {u : ι → X → ℝ}

theorem gradient_scalar_mul (D : LeviCivitaData g) (c : ℝ) (f : X → ℝ) (x : X) :
    D.gradient (fun y => c * f y) x = c • D.gradient f x := by
  apply (g.inner_isInvertible x).injective
  ext v
  rw [D.inner_gradient,mvfderiv_const_mul]
  simp only [map_smul,smul_apply,smul_eq_mul,D.inner_gradient]

theorem coordinate_sum (D : LeviCivitaData g)
    (hu : ∀ i, ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (u i))
    (hc : ∀ i, HasCompactSupport (u i)) (c : ι → ℝ) (s : Finset ι) :
    let w := fun y => ∑ i ∈ s, c i * u i y
    ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ w ∧ HasCompactSupport w ∧
      (∀ x, D.gradient w x = ∑ i ∈ s, c i • D.gradient (u i) x) ∧
      (∀ x v z, D.hessian w x v z = ∑ i ∈ s, c i * D.hessian (u i) x v z) ∧
      ∀ x, D.laplacian w x = ∑ i ∈ s, c i * D.laplacian (u i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h₁ (x : X) : D.gradient (fun _ => (0:ℝ)) x = 0 := by
      simpa using gradient_scalar_mul D 0 (fun _ => (0:ℝ)) x
    have h₂ (x : X) (v z : TangentSpace (𝓡 (m+1)) x) : D.hessian (fun _ => (0:ℝ)) x v z = 0 := by
      simpa using D.hessian_const_mul 0 (fun _ => (0:ℝ)) x v z
    have h₃ (x : X) : D.laplacian (fun _ => (0:ℝ)) x = 0 := by
      simpa using D.laplacian_const_mul 0 (fun _ => (0:ℝ)) x
    simp only [Finset.sum_empty]
    exact ⟨contMDiff_const,HasCompactSupport.zero,h₁,h₂,h₃⟩
  | @insert i s hi ih =>
    obtain ⟨hs,hk,hg,hh,hl⟩ := ih
    have hv : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (fun y => c i * u i y) :=
      contMDiff_const.mul (hu i)
    have hvc : HasCompactSupport (fun y => c i * u i y) :=
      HasCompactSupport.mul_left (f := fun _ => c i) (hc i)
    simp only [Finset.sum_insert hi]
    refine ⟨hv.add hs,hvc.add hk,fun x => ?_,fun x v z => ?_,fun x => ?_⟩
    · rw [D.gradient_add ((hv x).mdifferentiableAt (by simp)) ((hs x).mdifferentiableAt (by simp)),
        gradient_scalar_mul,hg]
    · rw [D.hessian_add hv hs,D.hessian_const_mul,hh]
    · rw [D.laplacian_add hv hs,D.laplacian_const_mul,hl]

variable [Fintype ι] {B L : ℝ}

theorem hessianSq_combination (D : LeviCivitaData g) (c : ι → ℝ) (x : X) {w : X → ℝ}
    (hw : ∀ v z, D.hessian w x v z = ∑ i, c i * D.hessian (u i) x v z) :
    hessianSq D w x ≤ (∑ i, (c i)^2) * ∑ i, hessianSq D (u i) x := by
  let e := g.orthonormalBasis x
  unfold hessianSq
  simp_rw [hw]
  calc
    _ ≤ ∑ j, ∑ k, (∑ i, (c i)^2) * ∑ i, (D.hessian (u i) x (e j) (e k))^2 :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
        Finset.sum_mul_sq_le_sq_mul_sq _ c _
    _ = _ := by
      simp only [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm (f := fun i j => ∑ k,
        (D.hessian (u i) x (e j) (e k))^2)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem gradient_combination_le (D : LeviCivitaData g) (c : ι → ℝ) (x : X) {w : X → ℝ}
    (hw : D.gradient w x = ∑ i, c i • D.gradient (u i) x)
    (hB : 0 ≤ B) (hc : ∀ i, |c i| ≤ B)
    (hl : ∀ i, g.tangentNorm x (D.gradient (u i) x) ≤ L) :
    g.tangentNorm x (D.gradient w x) ≤ Fintype.card ι * (B * L) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change ‖D.gradient w x‖ ≤ _
  rw [hw]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, B * L := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (hc i) (hl i) (Real.sqrt_nonneg _) hB
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem coeff_sq_sum_le {c : ι → ℝ} (hc : ∀ i, |c i| ≤ B) :
    ∑ i, (c i)^2 ≤ Fintype.card ι * B^2 := by
  calc
    _ ≤ ∑ _i : ι, B^2 := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs (c i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hc i) _
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end CheegerColding
