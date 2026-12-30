import KahlerRigidity.VectorEnergyComponent
import KahlerRigidity.VectorEnergyFrame

/-!
# Local energy decomposition for the weighted vector equation

A finite number of smooth compactly supported fields suffice to
represent the solution almost everywhere on the specified compact set.
All coefficients belong to one Dirichlet energy space.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open PoincareMT.LeviCivitaData.Dirichlet
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => EuclideanSpace ℝ (Fin m)
local notation "TX" => TangentSpace (𝓡 m)
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
local notation "IT" => ((𝓡 m).prod 𝓘(ℝ, H))

variable {V W A : (y : X) → TangentSpace (𝓡 m) y} {θ : X → ℝ} {x : X}

variable {f : X → ℝ}


variable [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X]

theorem local_energy_decomposition (hm : 0 < m) (B : MeasurableFrame g)
    (hθ : ContMDiff Iᵣ R ∞ θ)
    (hu : MemLp (B.weighted θ V) 2 g.volumeMeasure)
    (he : ∀ W : TM, ContMDiff Iᵣ IT ∞ (T% W) → HasCompactSupport W →
      (∫ x, g.inner x (V x) (weightedLaplacian K θ W x) * Real.exp (-θ x) ∂g.volumeMeasure) = 0)
    (S : Set X) (hS : IsCompact S) :
    ∃ (Ω : Set X) (k : ℕ) (U : Fin k → TM) (a : Fin k → H1Zero D Ω),
      IsOpen Ω ∧ IsCompact (closure Ω) ∧
      (∀ i, ContMDiff Iᵣ IT ∞ (T% (U i)) ∧ HasCompactSupport (U i)) ∧
      ∀ᵐ x ∂g.volumeMeasure, x ∈ S → V x = ∑ i, toL2 D Ω (a i) x • U i x := by
  obtain ⟨k,Z,U,hZ,hU,h⟩ := dual_frame_on g hθ hS
  have hC : IsCompact (⋃ i, tsupport (Z i)) := isCompact_iUnion fun i => (hZ i).2.isCompact
  obtain ⟨χ,hχ,cχ,_,_,hone⟩ := exists_contMDiff_cutoff_of_isCompact (n:=m)
    hC isOpen_univ (subset_univ _)
  let Ω := Function.support χ
  have hΩ : IsOpen Ω := isOpen_ne_fun hχ.continuous continuous_const
  have hcl : IsCompact (closure Ω) := cχ.isCompact
  have hs (i : Fin k) : tsupport (Z i) ⊆ Ω := by
    intro x hx
    have hx' : χ x = 1 := (hone x (mem_iUnion.mpr ⟨i,hx⟩)).eq_of_nhds
    exact hx'.trans_ne one_ne_zero
  choose a ha using fun i =>
    weighted_component_energy K B hm hθ hu he (hZ i).1 (hZ i).2 hΩ hcl (hs i)
  refine ⟨Ω,k,U,a,hΩ,hcl,hU,?_⟩
  filter_upwards [ae_all_iff.mpr ha] with x hx hxs
  exact (h x hxs (V x)).trans (Finset.sum_congr rfl fun i _ =>
    congrArg (fun t : ℝ => t • U i x) (hx i).symm)

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
