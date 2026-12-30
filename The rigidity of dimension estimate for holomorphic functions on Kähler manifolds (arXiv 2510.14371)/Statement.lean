import KahlerRigidity

/-!
# Interface tests for the paper library

These examples expand the dimension thresholds, the metric conclusion
and the growth quantifiers. The companion tests in Compactness cover
the measured arguments and the full biholomorphic conclusion.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Metric MeasureTheory
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity

universe u

/- Definition 2.1 and Theorem 2.5. Nonconstancy excludes the vacuous
degree-zero equality. No splitting principle is an input. -/
example {n : ℕ} (Y : KahlerFactor.{u} n)
    (f : holomorphicAlgebra n (X := Y.X))
    (hg : (exponents Y.p f.val).Nonempty)
    (hne : ∃ x, f.val x ≠ f.val Y.p)
    (he : (covariantOrder Y.D Y.p f.val : ℝ) = sInf (exponents Y.p f.val)) :
    Nonempty (KahlerFactor.Split Y (n-1)) :=
  Y.theorem_2_5_covariant f hg hne he

namespace Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding

variable {m n d : ℕ} {X : Type u} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

/- Theorem 1.5. -/
example (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hpos : 1 ≤ d) (p : X) :
    Module.finrank ℂ (O n p d) ≤ (n+d).choose d ∧
    (Module.finrank ℂ (O n p d) = (n+d).choose d ↔ FlatAt n p) :=
  K.theorem_1_5 ha (K.real_dimension_of_atlas ha p) hc hd hb hpos p

/- Theorem 1.6. Both proof routes have the same input and target.
The isometry uses the Euclidean norm, with holomorphicity stated
in ordinary complex coordinates. -/
example (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : (n+d).choose d - (n+d-2).choose (d-1) + 1 ≤ Module.finrank ℂ (O n p d)) :
    SimplyConnectedSpace X ∧ ∃ E : EuclideanSpace ℂ (Fin n) ≃ᵢ X, E 0 = p ∧
      MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
        (fun z : Fin n → ℂ => E (WithLp.toLp 2 z)) ∧
      MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
        (fun x => WithLp.ofLp (E.symm x)) :=
  K.theorem_1_6_paper ha hc hd hb hn hpos hsize

example (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : (n+d).choose d - (n+d-2).choose (d-1) + 1 ≤ Module.finrank ℂ (O n p d)) :
    SimplyConnectedSpace X ∧ FlatAt n p :=
  K.theorem_1_6 ha hc hd hb hn hpos hsize

/- Theorem 6.2. Only holomorphic sectional curvature occurs here. -/
example (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hsec : ∀ x (v : TangentSpace (𝓡 m) x), v ≠ 0 → 0 ≤ D.sectionalCurvature x v (K.J x v))
    (hpos : 1 ≤ d) (p : X) :
    Module.finrank ℂ (O n p d) ≤ (n+d).choose d ∧
    (Module.finrank ℂ (O n p d) = (n+d).choose d ↔ FlatAt n p) :=
  K.theorem_6_2 ha (K.real_dimension_of_atlas ha p) hc hd hsec hpos p

/- Theorem 1.7 at real growth orders. -/
example {l : ℕ} {Y : Type u} [MetricSpace Y] [ConnectedSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin (l+1))) Y] [IsManifold (𝓡 (l+1)) ∞ Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 Y]
    {G : RiemannianMetric (l+1) Y} {D₀ : LeviCivitaData G} (J : ParallelComplexStructure D₀)
    (ha : J.AtlasCompatible n) (hc : MetricComplete G)
    (hd : ∀ x y, dist x y = (G.edist x y).toReal) (hb : J.NonnegativeBisectional) :
    ∀ c : ℝ, 0 < c → ∃ d₀ : ℝ, 1 ≤ d₀ ∧ ∀ t ≥ d₀, ∀ q : Y,
      c * t^n ≤ (Module.finrank ℂ (GrowthApproximation.realGrowth (holomorphicAlgebra n) q t) : ℝ) →
        ∃ x : Y, ∃ a : ℝ, 0 < a ∧ ∀ r : ℝ, 0 < r →
          a * r^(2*n) ≤ (G.volumeMeasure (ball x r)).toReal :=
  J.theorem_1_7_real ha (J.real_dimension_of_atlas ha (Classical.choice inferInstance)) hc hd hb

end Liu.ParallelComplexStructure
end KahlerRigidity
