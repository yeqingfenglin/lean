import Applications.ConePotentialSharp
import KahlerRigidity.GrowthExtension
import KahlerRigidity.GrowthProper

/-!
# Extending strictly plurisubharmonic functions from large balls
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle NNReal ENNReal

namespace CheegerColding.ConePotential

open KahlerRigidity KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m n N : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 (m+1)
local notation "TX" => TangentSpace (𝓡 (m+1))
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℂ,Fin n → ℂ)



/-- A sharp potential at radius 5r yields the outer potential at r. -/
theorem cone_outer (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hvol : MaximalVolumeGrowth g.volumeMeasure n)
    (p : X) : K.OuterPotentials p := by
  have ht : Tendsto (fun r : ℝ => 5*r) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [eventually_gt_atTop 0,ht.eventually
    (K.sharp_cone_potential_of_volume hm hdim hc hd hb hvol p
      (by norm_num : 0 < (1:ℝ)/1000))] with r hr hh
  obtain ⟨u,hu⟩ := hh
  refine ⟨u,hu.smooth,?_⟩
  intro y hy
  have h : y ∈ ball p (5*r) := closedBall_subset_ball (by linarith) hy
  refine ⟨(hu.value y h).trans ?_,fun v hv =>
    lt_of_lt_of_le (mul_pos (by norm_num : 0 < (2:ℝ)-1/1000) (g.pos y _ hv)) (hu.levi y h v)⟩
  linarith only [sq_nonneg r]

end CheegerColding.ConePotential
