import Applications.ConePolePromotion
import Applications.ConeShellCoordinate

/-!
# Uniform poles at all centers from local weighted approximation

The approximate frame induction and multiplicative scale selection
give a separating shell on a ball comparable to any prescribed ball.
The pole and its cutoff use the very same selected radius.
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
local notation "T" => TangentSpace (𝓡 (m+1))
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℂ,Fin n → ℂ)


variable [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

theorem shell_scales_of_solve (ha : K.AtlasCompatible n)
    (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hvol : MaximalVolumeGrowth g.volumeMeasure n)
    (hsolve : BallSolve K n) :
    ∃ (c : ℝ) (N : ℕ) (B : ℝ), 0 < c ∧ 0 < N ∧ 0 < B ∧
      ∀ (x : X) (R : ℝ), 0 < R → ∃ s ∈ Icc (c*R) R, ShellFamily n x s N B := by
  have hp := shell_promotion K ha hm hdim hc hd hb hvol hsolve
  obtain ⟨δ,N,B,hδ,hN,hB,hshell⟩ :=
    shell_family_of_solve K ha hm hdim hc hd hb hvol hsolve hp
  obtain ⟨c,hc',hscale⟩ := K.sharp_cone_scales_of_volume hm hdim hc hd hb hvol hδ
  refine ⟨c,N,B,hc',hN,hB,?_⟩
  intro x R hR
  obtain ⟨s,hs,u,hu⟩ := hscale x R hR
  exact ⟨s,hs,hshell x s ((mul_pos hc' hR).trans_le hs.1) u hu⟩

theorem shell_poles_of_solve (ha : K.AtlasCompatible n)
    (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hvol : MaximalVolumeGrowth g.volumeMeasure n)
    (hsolve : BallSolve K n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (x : X) (R : ℝ), 0 < R →
      ∃ s ∈ Icc (c*R) R, ∃ L : ℝ → X → ℝ, ∀ ε : ℝ, 0 < ε →
        ContMDiff Iᵣ IR ∞ (L ε) ∧ (∀ y, L ε y ≤ 0) ∧
        (∀ y, s/4 ≤ dist x y → L ε y = 0) ∧
        (∀ y, dist x y ≤ s/10 → L ε y ≤ Real.log (ε + C*(dist x y/s)^2)) ∧
        ∀ y v, -C/s^2 * g.inner y v v ≤ K.planeTrace (L ε) y v := by
  obtain ⟨c,N,B,hc',_,_,hscale⟩ := shell_scales_of_solve K ha hm hdim hc hd hb hvol hsolve
  obtain ⟨C,hC,hpole⟩ := shell_poles K ha hm hc hd hb N B
  refine ⟨c,C,hc',hC,?_⟩
  intro x R hR
  obtain ⟨s,hs,h⟩ := hscale x R hR
  exact ⟨s,hs,hpole x s ((mul_pos hc' hR).trans_le hs.1) h⟩

end CheegerColding.ConePotential
