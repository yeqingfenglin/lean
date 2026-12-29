import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# A parametrization of critical affine perturbations

Normalize an annihilator on a fixed vector. Only the projection of the
linear perturbation onto a fixed hyperplane can then be chosen freely.
The remaining row and the translation are forced.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding.Parity

open Module
open scoped ContDiff ENNReal

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev AffineParams (E V : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] := (E →L[ℝ] V) × V

def critical (f : E → V) (U : Set E) (v : V) : Set (AffineParams E V) :=
  {q | ∃ x ∈ U, f x + q.1 x + q.2 = 0 ∧
    ∃ φ : V →L[ℝ] ℝ, φ v = 1 ∧ ∀ y, φ (fderiv ℝ f x y + q.1 y) = 0}

abbrev hyperplane (φ : V →L[ℝ] ℝ) := LinearMap.ker φ.toLinearMap

abbrev evalKer (v : V) := hyperplane (ContinuousLinearMap.apply ℝ ℝ v)

abbrev CriticalParams (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : V) (φ : V →L[ℝ] ℝ) := E × evalKer v × (E →L[ℝ] ↥(hyperplane φ))

def forcedRow (v : V) (φ : V →L[ℝ] ℝ) (D C : E →L[ℝ] V) : E →L[ℝ] V :=
  C - (φ.comp (D + C)).smulRight v

def criticalParam (f : E → V) (v : V) (φ₀ : V →L[ℝ] ℝ)
    (t : CriticalParams E v φ₀) : AffineParams E V :=
  let A := forcedRow v (φ₀ + t.2.1.val) (fderiv ℝ f t.1)
    ((hyperplane φ₀).subtypeL.comp t.2.2)
  (A, -(f t.1 + A t.1))

variable {v : V} {φ₀ : V →L[ℝ] ℝ} {f : E → V} {U : Set E}

theorem critical_subset (h₀ : φ₀ v = 1) :
    critical f U v ⊆ criticalParam f v φ₀ '' {t | t.1 ∈ U} := by
  rintro ⟨A,b⟩ ⟨x,hx,hb,φ,hφ,h⟩
  let ψ : evalKer v := ⟨φ - φ₀, by
    change φ v - φ₀ v = 0
    rw [hφ,h₀,sub_self]⟩
  let C := A - (φ₀.comp A).smulRight v
  have hC (y : E) : C y ∈ hyperplane φ₀ := by
    change φ₀ (A y - φ₀ (A y) • v) = 0
    simp [h₀]
  let B := C.codRestrict (hyperplane φ₀) hC
  have he : forcedRow v (φ₀ + ψ.val) (fderiv ℝ f x)
      ((hyperplane φ₀).subtypeL.comp B) = A := by
    have heφ : φ₀ + ψ.val = φ := add_sub_cancel _ _
    rw [heφ]
    ext y
    change (A y - φ₀ (A y) • v) -
      φ (fderiv ℝ f x y + (A y - φ₀ (A y) • v)) • v = A y
    rw [← add_sub_assoc, map_sub, h, map_smul, hφ, smul_eq_mul, mul_one, zero_sub, neg_smul]
    abel
  refine ⟨(x,ψ,B),hx,?_⟩
  change f x + A x + b = 0 at hb
  simp only [criticalParam,he,Prod.mk.injEq,true_and]
  exact (neg_eq_iff_add_eq_zero.mpr hb)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

theorem finrank_clm (E V : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] :
    finrank ℝ (E →L[ℝ] V) = finrank ℝ E * finrank ℝ V :=
  (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] V) ≃ₗ[ℝ] _).symm.finrank_eq.trans
    (finrank_linearMap ℝ ℝ E V)

theorem hyperplane_rank (h₀ : φ₀ v = 1) :
    1 + finrank ℝ ↥(hyperplane φ₀) = finrank ℝ V := by
  have hs : Function.Surjective φ₀.toLinearMap := fun r =>
    ⟨r • v,by change φ₀ (r • v) = r; simp [h₀]⟩
  have h := φ₀.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_self] at h
  exact h

theorem critical_rank (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (h₀ : φ₀ v = 1) :
    finrank ℝ (CriticalParams E v φ₀) + 1 = finrank ℝ (AffineParams E V) := by
  have hk := hyperplane_rank h₀
  have hw : 1 + finrank ℝ ↥(evalKer v) = finrank ℝ (V →L[ℝ] ℝ) :=
    hyperplane_rank (v := φ₀) (φ₀ := ContinuousLinearMap.apply ℝ ℝ v) h₀
  rw [finrank_clm,finrank_self,mul_one] at hw
  unfold CriticalParams AffineParams
  rw [finrank_prod,finrank_prod,finrank_prod,finrank_clm,finrank_clm]
  rw [← hk] at hw ⊢
  rw [← Nat.add_left_cancel hw]
  ring

end CheegerColding.Parity