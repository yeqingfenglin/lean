import Applications.LiuCriterion
import PoincareLib.Geometry.Riemannian.Compactness.IntrinsicMetric
import PoincareLib.Geometry.Riemannian.Connection.Construction

/-!
The rigidity theorems in terms of the intrinsic metric and cardinal rank.

These statements substitute the intrinsic metric, Borel measure space and
constructed Levi-Civita connection. They display the sign of the curvature
tensor, the binomial thresholds and the target maps. The only geometry
supplied by a caller consists of the connected manifold, the complete
metric, the parallel orthogonal complex structure, compatible charts and
the appropriate curvature inequality.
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
  (g : RiemannianMetric m X) (K : ParallelComplexStructure g.leviCivitaData)

/-- Membership checks designated spaces against the growth inequality on all points. -/
theorem integral_membership (p : X) (d : ℕ) (f : X → ℂ) :
    letI := g.toMetricSpace
    f ∈ O n p d ↔ MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) f ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * (1 + (g.edist p x).toReal)^d := by
  rfl

theorem real_membership (p : X) (d : ℝ) (f : X → ℂ) :
    letI := g.toMetricSpace
    f ∈ realGrowth (holomorphicAlgebra n) p d ↔
      MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) f ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * (1 + (g.edist p x).toReal)^d := by
  rfl

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

/-- No noncollapsing, splitting, flatness or uniformization input. -/
theorem intrinsic_main
    (charts : ∀ x : X, let c := chartAt (Fin n → ℂ) x
      ContMDiffAt (𝓡 m) 𝓘(ℝ, Fin n → ℂ) ∞ c x ∧
      ∀ w, mvfderiv (𝓡 m) c x (K.J x w) = Complex.I • mvfderiv (𝓡 m) c x w)
    (complete : letI := g.toMetricSpace; CompleteSpace X)
    (curv : ∀ x (u v : TangentSpace (𝓡 m) x),
      0 ≤ g.leviCivitaData.curvatureTensor x u (K.J x u) v (K.J x v)) :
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
  let _ := g.toMetricSpace
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  have h := (K.paper_main_results (n := n) charts complete g.toMetricSpace_dist curv).2.2
  refine ⟨h.1,h.2.1,fun hdim => ?_⟩
  obtain ⟨⟨q,c,hc,hball⟩,e⟩ := h.2.2 hdim
  refine ⟨⟨q,c,hc,fun r hr => ?_⟩,e⟩
  rw [← g.toMetricSpace_ball q r]
  exact hball r hr

/-- Theorem 1.7 with a real order chosen after the cutoff. -/
theorem intrinsic_large_order
    (charts : K.AtlasCompatible n)
    (complete : letI := g.toMetricSpace; CompleteSpace X)
    (curv : ∀ x (u v : TangentSpace (𝓡 m) x),
      0 ≤ g.leviCivitaData.curvatureTensor x u (K.J x u) v (K.J x v)) :
    letI := g.toMetricSpace
    letI : MeasurableSpace X := borel X
    letI : BorelSpace X := ⟨rfl⟩
    (∀ p : X, ∀ a : ℝ, 0 ≤ a →
      FiniteDimensional ℂ (realGrowth (holomorphicAlgebra n) p a)) ∧
    ∀ c : ℝ, 0 < c → ∃ a₀ : ℝ, 1 ≤ a₀ ∧ ∀ a ≥ a₀, ∀ p : X,
      c * a^n ≤ (Module.finrank ℂ (realGrowth (holomorphicAlgebra n) p a) : ℝ) →
        ∃ q : X, ∃ b : ℝ, 0 < b ∧ ∀ r : ℝ, 0 < r →
          b * r^(2*n) ≤ (g.volumeMeasure (g.ball q r)).toReal := by
  let _ := g.toMetricSpace
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  have h := K.paper_main_results charts complete g.toMetricSpace_dist curv
  refine ⟨fun p a ha => (h.1 p a ha).1,fun c hc => ?_⟩
  obtain ⟨a₀,h₀,hsize⟩ := h.2.1 c hc
  refine ⟨a₀,h₀,fun a ha p hp => ?_⟩
  obtain ⟨q,b,hb,hball⟩ := hsize a ha p hp
  refine ⟨q,b,hb,fun r hr => ?_⟩
  rw [← g.toMetricSpace_ball q r]
  exact hball r hr

/-- Theorem 6.2 has no bisectional sign hypothesis. -/
theorem intrinsic_sectional
    (charts : K.AtlasCompatible n)
    (complete : letI := g.toMetricSpace; CompleteSpace X)
    (curv : ∀ x (u : TangentSpace (𝓡 m) x),
      0 ≤ g.leviCivitaData.curvatureTensor x u (K.J x u) u (K.J x u)) :
    letI := g.toMetricSpace
    ∀ (p : X) (d : ℕ), 1 ≤ d →
      FiniteDimensional ℂ (O n p d) ∧ Module.rank ℂ (O n p d) ≤ ↑((n+d).choose d) ∧
      (Module.rank ℂ (O n p d) = ↑((n+d).choose d) ↔
        ∃ E : EuclideanSpace ℂ (Fin n) ≃ᵢ X, E 0 = p ∧
          MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
            (fun z : Fin n → ℂ => E (WithLp.toLp 2 z)) ∧
          MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
            (fun x => WithLp.ofLp (E.symm x))) := by
  let _ := g.toMetricSpace
  intro p d hd
  exact K.theorem_6_2_rank charts complete g.toMetricSpace_dist
    (fun x u => by rw [zero_mul]; exact curv x u) hd p

end KahlerRigidity.PaperSupplement
