import KahlerRigidity.GlobalPolePSH
import KahlerRigidity.LiuCoordinates

/-!
# Smooth regularizations of a prescribed logarithmic pole

A single multiple of a globally strict background potential dominates
the negative part of the plane trace for all regularization parameters.
The correction is supported in the prescribed neighborhood and has the
same logarithmic strength as the squared intrinsic distance near its pole.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

open Set Filter PoincareMT Metric
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "E" => (Fin n → ℂ)
local notation "J₀" => 𝓘(ℝ, Fin n → ℂ)
local notation "J₁" => 𝓘(ℂ, Fin n → ℂ)
local notation "TX" => TangentSpace (𝓡 m)

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

open ParallelTranslation LocalPSH PshLines


theorem exists_global_pole [ConnectedSpace X]
    (ha : K.AtlasCompatible n) (hi : RealInverseCharts m n X)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {W : X → ℝ} (hW : ContMDiff Iᵣ R ∞ W)
    (ht : ∀ x v, v ≠ 0 → 0 < K.planeTrace W x v)
    (p : X) {U : Set X} (hU : IsOpen U) (hp : p ∈ U) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ → X → ℝ,
      ∀ ε ∈ Ioc (0:ℝ) 1,
        ContMDiff Iᵣ R ∞ (L ε) ∧
        (∀ x, L ε x ≤ C) ∧
        (∀ x ∉ U, L ε x = 0) ∧
        (∀ x v, 0 ≤ K.planeTrace (fun y => B * W y + L ε y) x v) ∧
        (∀ x ∈ ball p r, L ε x ≤ Real.log (ε + C * dist x p ^ 2)) ∧
        (∀ x ∉ ball p r, -C ≤ L ε x) ∧
        ∀ x ∈ ball p r, Real.log (ε + C⁻¹ * dist x p ^ 2) ≤ L ε x := by
  let : ProperSpace X := proper_of_complete hc hd
  obtain ⟨P⟩ := K.exists_pole_data ha hi hd p hU hp
  obtain ⟨B,hB,hpsh⟩ := P.psh_background hW ht
  obtain ⟨C,hC,hval⟩ := P.value_bounds
  refine ⟨B,C,hB,hC,P.r,P.radius,P.weight,fun ε hε => ?_⟩
  obtain ⟨hu,hnear,hfar,hlow⟩ := hval ε hε
  exact ⟨P.weight_smooth hε.1,hu,fun x hx => P.weight_zero ε (fun h => hx (P.subset h)),
    hpsh ε hε,hnear,hfar,hlow⟩

end KahlerRigidity.Liu.ParallelComplexStructure
