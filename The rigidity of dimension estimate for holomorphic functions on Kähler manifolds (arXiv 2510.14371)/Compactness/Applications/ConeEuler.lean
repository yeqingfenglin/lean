import Applications.ConeEulerSup
import Applications.ConeVector

/-!
# Uniform approximation by a holomorphic Euler field

One sharp potential gives the radial estimate for the entire splitting.
Its approximating vector field acts by a single operator on functions.
The a.e. identities are used only to compare squared means. The
pointwise tangency conclusion comes directly from the same field estimate.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter Metric MeasureTheory PoincareMT
open scoped Topology ContDiff Manifold Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

open _root_.CheegerColding.ConePotential
open _root_.CheegerColding.ConeEuler
open UniformEuler GrowthApproximation

variable {m n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

/-- From the weighted tangent bundle estimate to the local Euler action. -/
theorem local_euler_of_vector_solve (ha : K.AtlasCompatible n) (hm : 0 < m)
    (hdim : m+1 = 2*n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hvol : MaximalVolumeGrowth g.volumeMeasure n)
    (hsolve : VectorSolve K n) (p : X) : LocalEuler m n p := by
  intro d S ε hε
  obtain ⟨θ,hθ,hs⟩ := sup_on_layers K ha hm hdim hc hd hb hvol S hε
  obtain ⟨δ,hδ,hv⟩ := vector_approximation K hm hdim hc hd hb hvol hsolve p θ hθ
  have hq := K.sharp_radial_homogeneity_of_volume ha hm hdim hc hd hb hvol S
    (lt_min hδ hθ)
  have hsc : Tendsto (fun R : ℝ => 32*R) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<32)
  filter_upwards [hs,hsc.eventually hv,hsc.eventually hq,eventually_gt_atTop (0:ℝ)]
    with R hsup hvec hrad hR
  obtain ⟨u,hu,hr⟩ := hrad
  obtain ⟨L,V,hL,hV,ht,hbnd⟩ := hvec u (hu.weaken K (min_le_left _ _))
  refine ⟨L,fun f hf => hL f hf.1,fun x => ?_,?_⟩
  · obtain ⟨v,he⟩ := ht x
    exact ⟨v,fun f hf => he f hf.1⟩
  intro a ha' f hf
  have hf' := (S.le a ha' hf).1
  have hLf := hL f hf'
  have hF := (holomorphicAlgebra n).sub_mem hLf ((holomorphicAlgebra n).smul_mem hf' (a:ℂ))
  refine hsup a ha' f hf _ hF ?_
  rw [show 32*R/16 = 2*R by ring] at hbnd
  exact mean_error K ha hm hc hd hb hR hθ hf' (MDifferentiable.continuous hLf)
    (hV f hf') hbnd ((hr a ha' f hf).weaken
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)))

end KahlerRigidity.Liu.ParallelComplexStructure
