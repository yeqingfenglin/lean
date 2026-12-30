import Applications.CurvatureCheck
import Applications.ClosedFormCheck
import Applications.IntrinsicCheck

/-!
# Rigidity from a closed fundamental form

Derive parallelism from closedness and the compatible complex atlas.
The curvature sign condition is stated on the
entire +i eigenspace of the complexification. The metric, the distance, the
Borel structure and the Levi-Civita connection all come from the given g.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000

open PoincareMT MeasureTheory
open KahlerRigidity KahlerRigidity.Liu KahlerRigidity.Liu.GrowthApproximation
open scoped Manifold ContDiff Bundle ENNReal

namespace KahlerRigidity.PaperSupplement
variable {m n : ℕ} {X : Type*} [TopologicalSpace X] [T3Space X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X]
  (g : RiemannianMetric m X) (H : HermitianData g)
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

open ComplexCurvature

def type10 (x : X) (a : TangentSpace (𝓡 m) x × TangentSpace (𝓡 m) x) : Prop :=
  (H.J x a.1,H.J x a.2) = (-a.2,a.1)

def nonnegativeBisectional : Prop :=
  letI := g.toMetricSpace
  ∀ x, ∀ a b, type10 g H x a → type10 g H x b →
    0 ≤ (curvature g.leviCivitaData x a (conjugate a) b (conjugate b)).re

def nonnegativeSectional : Prop :=
  letI := g.toMetricSpace
  ∀ x, ∀ a, type10 g H x a →
    0 ≤ (curvature g.leviCivitaData x a (conjugate a) a (conjugate a)).re

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
private theorem real_bisec (charts : H.Compatible n) (closed : H.Closed)
    (curv : nonnegativeBisectional g H) :
    ∀ x, ∀ u v, 0 ≤ g.leviCivitaData.curvatureTensor x u (H.J x u) v (H.J x v) := by
  let _ := g.toMetricSpace
  let K := H.toParallel g.leviCivitaData charts closed
  apply K.bisectionalLowerBound_zero.mp
  apply (bisectional_iff K 0).mpr
  intro y a b ha hb
  rw [zero_mul]
  exact curv y a b ha hb

theorem from_closed_main (charts : H.Compatible n) (closed : H.Closed)
    (complete : letI := g.toMetricSpace; CompleteSpace X)
    (curv : nonnegativeBisectional g H) :
    letI := g.toMetricSpace
    letI : MeasurableSpace X := borel X
    letI : BorelSpace X := ⟨rfl⟩
    (∀ (p : X) (d : ℕ), FiniteDimensional ℂ (O n p d) ∧
      Module.rank ℂ (O n p d) ≤ ↑((n+d).choose d) ∧
      (1 ≤ d → (Module.rank ℂ (O n p d) = ↑((n+d).choose d) ↔
        ∃ E : EuclideanSpace ℂ (Fin n) ≃ᵢ X, E 0 = p ∧
          MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
            (fun z : Fin n → ℂ => E (WithLp.toLp 2 z)) ∧
          MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
            (fun x => WithLp.ofLp (E.symm x))))) ∧
    ((∃ (p : X) (d : ℕ), 1 ≤ d ∧
      ↑((n+d).choose d - (n+d-2).choose (d-1) + 1) ≤ Module.rank ℂ (O n p d)) →
      SimplyConnectedSpace X ∧ ∀ q : X,
      ∃ E : EuclideanSpace ℂ (Fin n) ≃ᵢ X, E 0 = q ∧
        MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
          (fun z : Fin n → ℂ => E (WithLp.toLp 2 z)) ∧
        MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
          (fun x => WithLp.ofLp (E.symm x))) ∧
    ((∃ (p : X) (d : ℕ), 1 ≤ d ∧
      ↑((n-1+d).choose d + 1) ≤ Module.rank ℂ (O n p d)) →
      (∃ q : X, ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r →
        c * r^(2*n) ≤ (g.volumeMeasure (g.ball q r)).toReal) ∧
      ∃ e : X ≃ (Fin n → ℂ),
        MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) e ∧
        MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) e.symm) := by
  let K := H.toParallel g.leviCivitaData charts closed
  have ha : K.AtlasCompatible n := H.toParallel_atlas g.leviCivitaData charts closed
  exact intrinsic_main g K ha complete (real_bisec g H charts closed curv)

theorem from_closed_large_order (charts : H.Compatible n) (closed : H.Closed)
    (complete : letI := g.toMetricSpace; CompleteSpace X)
    (curv : nonnegativeBisectional g H) :
    letI := g.toMetricSpace
    letI : MeasurableSpace X := borel X
    letI : BorelSpace X := ⟨rfl⟩
    (∀ p : X, ∀ a : ℝ, 0 ≤ a →
      FiniteDimensional ℂ (realGrowth (holomorphicAlgebra n) p a)) ∧
    ∀ c : ℝ, 0 < c → ∃ a₀ : ℝ, 1 ≤ a₀ ∧ ∀ a ≥ a₀, ∀ p : X,
      c * a^n ≤ (Module.finrank ℂ (realGrowth (holomorphicAlgebra n) p a) : ℝ) →
        ∃ q : X, ∃ b : ℝ, 0 < b ∧ ∀ r : ℝ, 0 < r →
          b * r^(2*n) ≤ (g.volumeMeasure (g.ball q r)).toReal := by
  let K := H.toParallel g.leviCivitaData charts closed
  have ha : K.AtlasCompatible n := H.toParallel_atlas g.leviCivitaData charts closed
  exact intrinsic_large_order g K ha complete (real_bisec g H charts closed curv)

theorem from_closed_sectional (charts : H.Compatible n) (closed : H.Closed)
    (complete : letI := g.toMetricSpace; CompleteSpace X)
    (curv : nonnegativeSectional g H) :
    letI := g.toMetricSpace
    ∀ (p : X) (d : ℕ), 1 ≤ d →
      FiniteDimensional ℂ (O n p d) ∧ Module.rank ℂ (O n p d) ≤ ↑((n+d).choose d) ∧
      (Module.rank ℂ (O n p d) = ↑((n+d).choose d) ↔
        ∃ E : EuclideanSpace ℂ (Fin n) ≃ᵢ X, E 0 = p ∧
          MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
            (fun z : Fin n → ℂ => E (WithLp.toLp 2 z)) ∧
          MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
            (fun x => WithLp.ofLp (E.symm x))) := by
  let K := H.toParallel g.leviCivitaData charts closed
  have ha : K.AtlasCompatible n := H.toParallel_atlas g.leviCivitaData charts closed
  apply intrinsic_sectional g K ha complete
  let _ := g.toMetricSpace
  have h : K.SectionalLowerBound 0 := by
    apply (sectional_iff K 0).mpr
    intro x a ha'
    rw [zero_mul]
    exact curv x a ha'
  intro x u
  simpa only [zero_mul] using h x u

end KahlerRigidity.PaperSupplement
