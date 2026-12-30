import KahlerRigidity.FiniteFibersRowDerivative

/-!
# Piola identity in arbitrary complex rank

The divergence of a complex cofactor applied to a real gradient is
the real part of the alternating complex derivative. This argument
requires no rank hypothesis and remains valid across critical points.
-/


noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000

open Set Filter MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure.Jacobian

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {F : X → Fin n → ℂ}

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 m) y
local notation "TX" => TangentSpace (𝓡 m)
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "E" => (Fin n → ℂ)
local notation "Idx" => (Fin n ⊕ Fin n)

open UniformWeight

open scoped ComplexConjugate
open Equiv


def cofactor (D : LeviCivitaData g) (F : X → Fin n → ℂ) (i : Fin n)
    (ζ : ℂ) (x : X) : TX x :=
  ∑ σ : Perm (Fin n),
    ((ζ * signedProduct (rowGram D F x) i σ).re • frame D F (Sum.inl (σ i)) x +
    (ζ * signedProduct (rowGram D F x) i σ).im • frame D F (Sum.inr (σ i)) x)

open private harmonic_product_integral from KahlerRigidity.FiniteFibersPiola

variable [MeasurableSpace X] [BorelSpace X] [PreconnectedSpace X]

theorem cofactor_piola (hf : HolomorphicTuple K F) (i : Fin n) (ζ : ℂ)
    {u : X → ℝ} (hu : ContMDiff Iᵣ R ∞ u) (ht : HasCompactSupport u) :
    Integrable (fun x => mvfderiv Iᵣ u x (cofactor D F i ζ x)) g.volumeMeasure ∧
      (∫ x, mvfderiv Iᵣ u x (cofactor D F i ζ x) ∂g.volumeMeasure) = 0 := by
  let c (σ : Perm (Fin n)) (x : X) := ζ * signedProduct (rowGram D F x) i σ
  let h (σ : Perm (Fin n)) (x : X) : ℝ :=
    ((c σ x).re * mvfderiv Iᵣ u x (frame D F (Sum.inl (σ i)) x) +
      u x * mvfderiv Iᵣ (fun y => (c σ y).re) x (frame D F (Sum.inl (σ i)) x)) +
    ((c σ x).im * mvfderiv Iᵣ u x (frame D F (Sum.inr (σ i)) x) +
      u x * mvfderiv Iᵣ (fun y => (c σ y).im) x (frame D F (Sum.inr (σ i)) x))
  have hh (σ : Perm (Fin n)) : Integrable (h σ) g.volumeMeasure ∧
      (∫ x, h σ x ∂g.volumeMeasure) = 0 := by
    have hc : RowSmooth (m := m) (c σ) := (RowSmooth.const ζ).mul (signed_smooth K hf i σ)
    obtain ⟨h₁,h₁'⟩ := harmonic_product_integral K hf (Sum.inl (σ i)) hu ht hc.1
    obtain ⟨h₂,h₂'⟩ := harmonic_product_integral K hf (Sum.inr (σ i)) hu ht hc.2
    refine ⟨h₁.add h₂,?_⟩
    unfold h
    rw [integral_add h₁ h₂,h₁',h₂',zero_add]
  have hz (x : X) : (∑ σ : Perm (Fin n), rowDerivative D F (c σ) x (σ i)).re = 0 := by
    have he : ∀ σ, rowDerivative D F (c σ) x (σ i) =
        ζ * rowDerivative D F (fun y => signedProduct (rowGram D F y) i σ) x (σ i) := by
      intro σ
      unfold c
      rw [rowDerivative_mul D F (RowSmooth.const _) (signed_smooth K hf i σ),rowDerivative_const,
        mul_zero,add_zero]
    simp_rw [he]
    rw [← Finset.mul_sum,cofactor_cancellation K hf,mul_zero,Complex.zero_re]
  have he : (fun x => mvfderiv Iᵣ u x (cofactor D F i ζ x)) =
      (fun x => ∑ σ : Perm (Fin n), h σ x) := by
    funext x
    conv_lhs => rw [← add_zero (mvfderiv _ _ _ _),← mul_zero (u x),← hz x]
    rw [Complex.re_sum,Finset.mul_sum,cofactor,map_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [map_add,map_smul,smul_eq_mul,rowDerivative,rowDifferential,
      Complex.sub_re,Complex.I_mul_re,h,c]
    ring
  rw [he]
  refine ⟨integrable_finsetSum _ (fun σ _ => (hh σ).1),?_⟩
  rw [integral_finsetSum _ (fun σ _ => (hh σ).1)]
  exact Finset.sum_eq_zero fun σ _ => (hh σ).2


end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
