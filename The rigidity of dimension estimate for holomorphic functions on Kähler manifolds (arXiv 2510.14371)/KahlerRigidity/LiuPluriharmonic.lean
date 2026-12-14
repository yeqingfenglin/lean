/-
Copyright (c) 2026 The PoincareLib contributors.
The local Hessian symmetry argument adapts PoincareConjecture commit
62db01af9388dc1d9b56b66d6674f4c09b2318a2, PoincareLib/Geometry/
Riemannian/Hessian/Symmetry.lean, using the pointwise commutator.
-/
import PoincareLib.Geometry.Riemannian.ScalarOperators.Divergence
import PoincareLib.Geometry.Riemannian.Hessian.Symmetry
import Mathlib.Analysis.Complex.Basic

/-!
# Pluriharmonicity and harmonicity from the Cauchy–Riemann equations

Work with the Levi-Civita connection of a real Riemannian metric and
a parallel orthogonal complex structure. The Cauchy–Riemann equations
identify the gradients. Differentiation and Hessian symmetry then give
zero trace on every complex line. The ordinary Laplacian vanishes by
invariance of the linear trace under change of basis.
-/

noncomputable section
namespace KahlerRigidity.Liu

open PoincareMT
open scoped Manifold ContDiff Bundle

universe u

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X}

/-- A parallel orthogonal complex structure for the specified connection. -/
structure ParallelComplexStructure (D : LeviCivitaData g) where
  J : (x : X) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x
  sq : ∀ x w, J x (J x w) = -w
  isometry : ∀ x a b, g.inner x (J x a) (J x b) = g.inner x a b
  smooth : ∀ (V : (y : X) → TangentSpace (𝓡 n) y) (x : X),
    ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% V) x →
    ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (T% (fun y => J y (V y))) x
  parallel : ∀ (V : (y : X) → TangentSpace (𝓡 n) y) (x : X),
    ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% V) x →
    ∀ w, D.connection (fun y => J y (V y)) x w = J x (D.connection V x w)

namespace ParallelComplexStructure

variable {D : LeviCivitaData g} (K : ParallelComplexStructure D) {u v : X → ℝ}

theorem skew (x : X) (a b : TangentSpace (𝓡 n) x) :
    g.inner x (K.J x a) b = -g.inner x a (K.J x b) := by
  have h := K.isometry x a (K.J x b)
  rw [K.sq, map_neg] at h
  rw [← h, neg_neg]

/-- Real form of complex linearity of the differential of `u + iv`. -/
def IsCR (u v : X → ℝ) : Prop :=
  ∀ x w, mvfderiv (𝓡 n) u x (K.J x w) = -mvfderiv (𝓡 n) v x w

variable {f : X → ℂ} {U : Set X}

omit [IsManifold (𝓡 n) ∞ X] in
/-- Real and imaginary parts inherit smoothness on the same set. -/
theorem smooth_parts_on (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℂ) ∞ f U) :
    ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => (f x).re) U ∧
    ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => (f x).im) U :=
  ⟨Complex.reCLM.contDiff.contMDiff.comp_contMDiffOn hf,
    Complex.imCLM.contDiff.contMDiff.comp_contMDiffOn hf⟩

omit [IsManifold (𝓡 n) ∞ X] in
/-- Smoothness passes to both real scalar components. -/
theorem smooth_parts (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => (f x).re) ∧
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => (f x).im) :=
  ⟨Complex.reCLM.contDiff.contMDiff.comp hf, Complex.imCLM.contDiff.contMDiff.comp hf⟩

omit [IsManifold (𝓡 n) ∞ X] in
private theorem mvfderiv_part {x : X} (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℂ) ∞ f x)
    (L : ℂ →L[ℝ] ℝ) (w : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 n) (L ∘ f) x w = L (mvfderiv (𝓡 n) f x w) := by
  rw [mvfderiv_comp x L.differentiableAt.mdifferentiableAt
    (hf.mdifferentiableAt (by simp))]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv, mfderiv_eq_fderiv,
    ContinuousLinearMap.fderiv]
  rfl

/-- Complex linearity on an open set gives the real Cauchy–Riemann equations there. -/
theorem isCR_of_mvfderiv_on (hU : IsOpen U) (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℂ) ∞ f U)
    (hlin : ∀ x ∈ U, ∀ w, mvfderiv (𝓡 n) f x (K.J x w) = Complex.I * mvfderiv (𝓡 n) f x w) :
    ∀ x ∈ U, ∀ w, mvfderiv (𝓡 n) (fun y => (f y).re) x (K.J x w) =
      -mvfderiv (𝓡 n) (fun y => (f y).im) x w := by
  intro x hx w
  have hfx := hf.contMDiffAt (hU.mem_nhds hx)
  change mvfderiv (𝓡 n) (Complex.reCLM ∘ f) x (K.J x w) =
    -mvfderiv (𝓡 n) (Complex.imCLM ∘ f) x w
  rw [mvfderiv_part hfx, mvfderiv_part hfx, hlin x hx]
  simp

/-- Complex linearity with respect to the given complex structure yields
the real Cauchy–Riemann equations. -/
theorem isCR_of_mvfderiv (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f)
    (hlin : ∀ x w, mvfderiv (𝓡 n) f x (K.J x w) = Complex.I * mvfderiv (𝓡 n) f x w) :
    K.IsCR (fun x => (f x).re) (fun x => (f x).im) :=
  fun x => K.isCR_of_mvfderiv_on isOpen_univ hf.contMDiffOn
    (fun y _ => hlin y) x (Set.mem_univ x)

theorem cr_im (hcr : K.IsCR u v) (x : X) (w : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 n) v x (K.J x w) = mvfderiv (𝓡 n) u x w := by
  have h := hcr x (K.J x w)
  rw [K.sq, map_neg] at h
  exact neg_injective h.symm

/-- Complex linearity of the differential in metric dual form at one point. -/
theorem gradient_im_at {x : X}
    (hcr : ∀ w, mvfderiv (𝓡 n) u x (K.J x w) = -mvfderiv (𝓡 n) v x w) :
    D.gradient v x = K.J x (D.gradient u x) := by
  apply (g.inner_isInvertible x).injective
  ext w
  rw [D.inner_gradient, K.skew, D.inner_gradient, hcr, neg_neg]

/-- Complex linearity of the differential in metric dual form. -/
theorem gradient_im (hcr : K.IsCR u v) :
    D.gradient v = fun x => K.J x (D.gradient u x) :=
  funext fun x => K.gradient_im_at (hcr x)

/-- The local gradient identity can be differentiated on an open set. -/
theorem hessian_im_on (hU : IsOpen U) (hu : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ u U)
    (hv : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ v U)
    (hcr : ∀ x ∈ U, ∀ w, mvfderiv (𝓡 n) u x (K.J x w) = -mvfderiv (𝓡 n) v x w)
    {x : X} (hx : x ∈ U) (a b : TangentSpace (𝓡 n) x) :
    D.hessian v x a b = -D.hessian u x a (K.J x b) ∧
    D.hessian v x a (K.J x b) = D.hessian u x a b := by
  have hux := hu.contMDiffAt (hU.mem_nhds hx)
  have hvx := hv.contMDiffAt (hU.mem_nhds hx)
  have hgu := D.contMDiffAt_gradient hux
  have heq : D.connection (D.gradient v) x =
      D.connection (fun y => K.J y (D.gradient u y)) x := by
    apply D.connection.isCovariantDerivativeOn.congr_of_eqOn
      ((D.contMDiffAt_gradient hvx).mdifferentiableAt (by simp))
      ((K.smooth _ x hgu).mdifferentiableAt (by simp)) (hU.mem_nhds hx)
    exact fun y hy => K.gradient_im_at (hcr y hy)
  simp only [D.hessian_eq_inner_connection_gradient hux,
    D.hessian_eq_inner_connection_gradient hvx, heq, K.parallel _ x hgu]
  exact ⟨K.skew x _ _, K.isometry x _ _⟩

/-- Covariantly differentiating complex linearity uses parallelism of J. -/
theorem hessian_im (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v) (hcr : K.IsCR u v)
    (x : X) (a b : TangentSpace (𝓡 n) x) :
    D.hessian v x a b = -D.hessian u x a (K.J x b) ∧
    D.hessian v x a (K.J x b) = D.hessian u x a b :=
  K.hessian_im_on isOpen_univ hu.contMDiffOn hv.contMDiffOn
    (fun y _ => hcr y) (Set.mem_univ x) a b

/-- Hessian symmetry uses only the scalar commutator at the point. -/
private theorem hessian_symm_at (D : LeviCivitaData g) {x : X}
    (hu : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ u x) (a b : TangentSpace (𝓡 n) x) :
    D.hessian u x a b = D.hessian u x b a := by
  let A := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) a
  let B := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) b
  have hA := FiberBundle.mdifferentiableAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) a
  have hB := FiberBundle.mdifferentiableAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) b
  have ht := (CovariantDerivative.torsion_eq_zero_iff D.connection).mp D.torsion_eq_zero hA hB
  have hc := Poincare.Manifold.VectorField.mfderiv_mlieBracket_eq_commutator_of_contMDiffAt
    A B x hu hA hB
  exact D.hessianOnFields_symm_of_commutator u (X := A) (Y := B) (x := x) ht hc.symm

/-- The real and imaginary Hessians have zero complex-line trace at
each interior point. No extension of the Cauchy–Riemann pair is needed. -/
theorem hessian_pair_on (hU : IsOpen U) (hu : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ u U)
    (hv : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ v U)
    (hcr : ∀ x ∈ U, ∀ w, mvfderiv (𝓡 n) u x (K.J x w) = -mvfderiv (𝓡 n) v x w)
    {x : X} (hx : x ∈ U) (w : TangentSpace (𝓡 n) x) :
    (D.hessian u x w w + D.hessian u x (K.J x w) (K.J x w) = 0) ∧
    (D.hessian v x w w + D.hessian v x (K.J x w) (K.J x w) = 0) := by
  obtain ⟨h₁, h₂⟩ := K.hessian_im_on hU hu hv hcr hx w w
  obtain ⟨h₃, h₄⟩ := K.hessian_im_on hU hu hv hcr hx (K.J x w) w
  constructor
  · rw [← h₂, hessian_symm_at D (hv.contMDiffAt (hU.mem_nhds hx)) w, h₃, neg_add_cancel]
  · rw [h₁, h₄, hessian_symm_at D (hu.contMDiffAt (hU.mem_nhds hx)) w, neg_add_cancel]

/-- The two scalar Hessians have zero trace on each complex line. -/
theorem hessian_pair (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v) (hcr : K.IsCR u v)
    (x : X) (w : TangentSpace (𝓡 n) x) :
    (D.hessian u x w w + D.hessian u x (K.J x w) (K.J x w) = 0) ∧
    (D.hessian v x w w + D.hessian v x (K.J x w) (K.J x w) = 0) :=
  K.hessian_pair_on isOpen_univ hu.contMDiffOn hv.contMDiffOn
    (fun y _ => hcr y) (Set.mem_univ x) w

/-- Conjugating the derivative of the gradient by `J` does not change
its trace. This computes the Laplacian in the rotated frame. -/
theorem laplacian_eq_sum_rotated {x : X} (hu : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ u x) :
    D.laplacian u x = ∑ i, D.hessian u x (K.J x (g.orthonormalBasis x i))
      (K.J x (g.orthonormalBasis x i)) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let e : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) x :=
    { (K.J x).toLinearMap with
      invFun := fun w => -(K.J x w)
      left_inv := fun w => by simp [K.sq]
      right_inv := fun w => by simp [K.sq] }
  rw [D.laplacian_eq_trace_connection_gradient hu, ← LinearMap.trace_conj' _ e.symm,
    LinearMap.trace_eq_sum_inner _ (g.orthonormalBasis x)]
  apply Finset.sum_congr rfl
  intro i _
  let w := g.orthonormalBasis x i
  let A := D.connection (D.gradient u) x
  change g.inner x w (-(K.J x (A (K.J x w)))) = D.hessian u x (K.J x w) (K.J x w)
  rw [map_neg, ← K.skew, D.hessian_eq_inner_connection_gradient hu]
  exact g.symm x _ _

/-- The trace of a scalar Hessian vanishes if its trace vanishes on every
complex line. No special choice of the metric's orthonormal basis is needed. -/
theorem laplacian_zero_of_pair {x : X} (hu : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ u x)
    (h : ∀ w, D.hessian u x w w + D.hessian u x (K.J x w) (K.J x w) = 0) :
    D.laplacian u x = 0 := by
  have hsum : D.laplacian u x + D.laplacian u x = 0 := by
    nth_rw 2 [K.laplacian_eq_sum_rotated hu]
    unfold LeviCivitaData.laplacian
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => h _
  linarith

/-- Real and imaginary parts of a smooth Cauchy–Riemann pair are harmonic. -/
theorem laplacian_pair (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v) (hcr : K.IsCR u v) (x : X) :
    D.laplacian u x = 0 ∧ D.laplacian v x = 0 :=
  ⟨K.laplacian_zero_of_pair (hu x) fun w => (K.hessian_pair hu hv hcr x w).1,
    K.laplacian_zero_of_pair (hv x) fun w => (K.hessian_pair hu hv hcr x w).2⟩

end ParallelComplexStructure
end KahlerRigidity.Liu
