import PoincareLib.Geometry.Riemannian.Comparison.Injectivity.Radius.TotalExponential
import PoincareLib.Geometry.Riemannian.Comparison.Laplacian.Branch.Complete
import PoincareLib.Geometry.Riemannian.Splitting.Busemann.Bochner
import PoincareLib.Geometry.Riemannian.Splitting.ParallelGradient.Geodesic

/-!
# Harmonic functions of constant gradient length in exponential coordinates

The Bochner identity makes each such function affine on every geodesic.
Completeness gives a single surjective exponential map for all these functions.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set PoincareMT PoincareMT.RiemannianMetric
open scoped Manifold ContDiff Bundle

namespace KahlerRigidity.CheegerColding

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T3Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]

/-- The initial velocity of a minimizing segment reaches its endpoint
under the canonical exponential of the complete metric. -/
theorem globalExponential_surjective [PreconnectedSpace X]
    (g : RiemannianMetric n X) (hc : MetricComplete g) (p : X) :
    Function.Surjective (g.globalExponential hc p) := by
  intro x
  obtain ⟨ε, hε, γ, hγ, h₀, h₁, _⟩ :=
    g.exists_minimizing_geodesic_of_metricComplete hc p x
  have hseg : g.IsGeodesicOn γ (Icc (0 : ℝ) 1) := by
    intro t ht
    exact hγ t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hp : γ 0 ∈ (extChartAt (𝓡 n) p).source := by
    rw [h₀]
    exact mem_extChartAt_source p
  have hd := (hseg.hasDerivAt_chart_at (by simp) p hp).1
  exact ⟨_, (g.globalExponential_eq_endpoint hc p _ hseg h₀ hd).trans h₁⟩

/-- A harmonic function of constant gradient length pulls back to its
first jet under the complete exponential at any base point. -/
theorem affine_globalExponential (g : RiemannianMetric n X) (D : LeviCivitaData g)
    (hc : MetricComplete g) (hric : ∀ x v, 0 ≤ D.ricci x v v) (p : X)
    (f : X → ℝ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hh : ∀ x, D.laplacian f x = 0)
    (hn : ∀ x y, g.inner x (D.gradient f x) (D.gradient f x) =
      g.inner y (D.gradient f y) (D.gradient f y))
    (v : TangentSpace (𝓡 n) p) :
    f (g.globalExponential hc p v) = f p + mvfderiv (𝓡 n) f p v := by
  have hz : HasZeroHessian D f :=
    D.hessian_eq_zero_of_harmonic_of_constant_normSq hf hric hh (fun x => hn x p)
  obtain ⟨hγ, h₀, _⟩ := g.globalGeodesic_spec hc p v
  have hd : deriv (f ∘ g.globalGeodesic hc p v) 0 =
      mvfderiv (𝓡 n) f (g.globalGeodesic hc p v 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (g.globalGeodesic hc p v) 0 1) := by
    have heq := congrArg (fun L => L 1) (mfderiv_comp 0
      ((hf _).mdifferentiableAt (by simp))
      ((hγ.contMDiffAt (mem_univ 0)).mdifferentiableAt (by simp)))
    rw [mfderiv_eq_fderiv] at heq
    exact heq
  have ha := comp_geodesic_eq_affine hf hz hγ 1
  rw [one_mul, hd, g.mfderiv_globalGeodesic_zero, h₀] at ha
  exact ha

/-- Simultaneous affine parametrization of all harmonic functions of
constant gradient length, using all tangent vectors at the base point. -/
theorem exists_affine_ray [PreconnectedSpace X]
    (g : RiemannianMetric n X) (D : LeviCivitaData g)
    (hc : MetricComplete g) (hric : ∀ x v, 0 ≤ D.ricci x v v) (p : X) :
    ∃ e : TangentSpace (𝓡 n) p → X, Function.Surjective e ∧
      ∀ f : X → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → (∀ x, D.laplacian f x = 0) →
        (∀ x y, g.inner x (D.gradient f x) (D.gradient f x) =
          g.inner y (D.gradient f y) (D.gradient f y)) →
        ∀ v, f (e v) = f p + mvfderiv (𝓡 n) f p v :=
  ⟨g.globalExponential hc p, globalExponential_surjective g hc p,
    affine_globalExponential g D hc hric p⟩

end KahlerRigidity.CheegerColding
