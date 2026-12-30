import KahlerRigidity.DomainDerivative
import KahlerRigidity.DomainRegularity

/-!
# Holomorphic representatives on smaller domains

All regularity assertions use an intermediate open set. The final
representative is smooth on the ambient manifold and holomorphic
on the requested open subset.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

open UniformSpace PoincareMT.LeviCivitaData.Dirichlet
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {Ω : Set X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
variable {φ β θ a b c d : X → ℝ}


variable [ProperSpace X] [PreconnectedSpace X]

theorem DomainSolution.smooth_interior (hm : 0 < m) {f : X → ℂ} (h : DomainSolution K Ω θ β f)
    (ho : IsOpen Ω) (hθ : ContMDiffOn Iᵣ R ∞ θ Ω) (hβ : ContMDiffOn Iᵣ R ∞ β Ω)
    (hcut : BoundaryCutoffs D Ω β)
    {U : Set X} (hU : IsOpen U) (hc : IsCompact (closure U)) (hs : closure U ⊆ Ω) :
    ∃ u : X → ℂ, u =ᵐ[g.volumeMeasure.restrict U] f ∧ ContMDiff Iᵣ 𝓘(ℝ, ℂ) ∞ u ∧
      ∀ x ∈ U, ∀ v, mvfderiv Iᵣ u x (K.J x v) = Complex.I * mvfderiv Iᵣ u x v := by
  obtain ⟨W,hW,hsub,hc',hs'⟩ := buffer_open hc ho hs
  obtain ⟨a,b,ha,hb,ea,eb⟩ := h.components K hm ho hθ hβ hcut hW hc' hs'
  obtain ⟨A,hA,_,hA'⟩ := weight_extension hW ha hc hsub
  obtain ⟨B,hB,_,hB'⟩ := weight_extension hW hb hc hsub
  let u := fun x => (A x : ℂ) + Complex.I * (B x : ℂ)
  have hu : ContMDiff Iᵣ 𝓘(ℝ, ℂ) ∞ u :=
    (Complex.ofRealCLM.contDiff.contMDiff.comp hA).add
      ((Complex.I • Complex.ofRealCLM).contDiff.contMDiff.comp hB)
  have hUW : U ⊆ W := subset_closure.trans hsub
  have he : u =ᵐ[g.volumeMeasure.restrict U] f := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hUW ea,
      ae_restrict_of_ae_restrict_of_subset hUW eb,ae_restrict_mem hU.measurableSet] with x hx hy hxu
    change (A x : ℂ) + Complex.I * (B x : ℂ) = f x
    rw [(hA' x (subset_closure hxu)).self_of_nhds,(hB' x (subset_closure hxu)).self_of_nhds,
      hx,hy,mul_comm,Complex.re_add_im]
  refine ⟨u,he,hu,fun x hx v => complex_linear_of_dbar_zero_at K hu ?_ v⟩
  exact h.dbar_zero K hm ho hθ hβ hcut hU (subset_closure.trans hs)
    (smooth_parts hu).1 (smooth_parts hu).2
    (he.mono fun _ hh => congrArg Complex.re hh)
    (he.mono fun _ hh => congrArg Complex.im hh) hx

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
