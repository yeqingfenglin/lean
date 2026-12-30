import KahlerRigidity.HighGrowthStrictWeight

/-!
# Geometric inputs for jet interpolation

There are two constructions of these inputs. The dimension threshold
supplies a weight by the Jacobian envelope. On a manifold of maximal
volume growth the proper-family construction gives a second weight.
The latter does not require any dimension information about the spaces
of holomorphic functions.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000

open Set PoincareMT Metric MeasureTheory
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {m n d : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

local notation "Iᵣ" => 𝓡 (m+1)

/-- The hypotheses used by the estimates at the interpolation points
and at infinity. The lower bound is intrinsic to the Borel volume. -/
structure JetControl (n : ℕ) (p : X) : Prop where
  noncompact : NoncompactSpace X
  lower : ∀ [MeasurableSpace X] [BorelSpace X],
    ∃ a : ℝ, 0 < a ∧ ∀ q : X, ∀ r : ℝ, 0 < r →
      a * r^(2*n) ≤ (g.volumeMeasure (ball q r)).toReal
  weight : ∃ (W : X → ℝ) (A B : ℝ), ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ W ∧
    (∀ x, W x ≤ A + B * Real.log (1 + dist p x)) ∧
    ∀ x v, v ≠ 0 → 0 < K.planeTrace W x v

variable [ConnectedSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

theorem jet_control_of_threshold
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d)) :
    K.JetControl n p := by
  obtain ⟨W,A,hW,hg,ht⟩ := K.high_growth_strict_weight ha hdim hc hd hb hsize
  refine ⟨noncompact_of_threshold hsize,?_,W,A,_,hW,hg,ht⟩
  intro _ _
  exact K.uniform_volume_lower ha hdim hc hd hb hsize

end KahlerRigidity.Liu.ParallelComplexStructure
