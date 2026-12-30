import KahlerRigidity.VectorHolomorphicLocal
import KahlerRigidity.VectorHolomorphicChart
import KahlerRigidity.AtlasInverse

/-!
# Holomorphic representatives in the given complex atlas
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "Iᵣ" => 𝓡 (m+1)
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ, E)
local notation "C" => 𝓘(ℂ, ℂ)
local notation "TX" => TangentSpace (𝓡 (m+1))
local notation "TM" => (∀ x : X, TangentSpace (𝓡 (m+1)) x)
variable {V : (y : X) → TangentSpace (𝓡 (m+1)) y} {θ : X → ℝ} {p : X} {Ω U : Set X}

variable [ProperSpace X] [ConnectedSpace X] (B : MeasurableFrame g)

theorem WeakHolomorphic.action_on (ha : K.AtlasCompatible n)
    (hdim : m+1 = 2*n) (hθ : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ θ)
    (hu : MemLp (B.weighted θ V) 2 g.volumeMeasure)
    (hw : WeakHolomorphic K θ V) (ho : IsOpen Ω)
    (hU : IsOpen U) (hC : IsCompact (closure U)) (hs : closure U ⊆ Ω)
    {f : X → ℂ} (hf : MDifferentiableOn Iₙ C f Ω) :
    ∃ F : X → ℂ, MDifferentiableOn Iₙ C F U ∧
      F =ᵐ[g.volumeMeasure.restrict U] fun x => mvfderiv Iᵣ f x (V x) := by
  obtain ⟨hreg,hlin⟩ := K.smooth_and_linear_on ha ho hf
  obtain ⟨F,he,hF,hJ⟩ := WeakHolomorphic.action_smooth K B (Nat.succ_pos m)
    hθ hu hw ho hU hC hs hreg hlin
  exact ⟨F,K.holomorphic_of_smooth_and_linear_on ha hdim hU hF.contMDiffOn hJ,he⟩

theorem WeakHolomorphic.action_global (ha : K.AtlasCompatible n)
    (hdim : m+1 = 2*n) (hθ : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ θ)
    (hu : MemLp (B.weighted θ V) 2 g.volumeMeasure)
    (hw : WeakHolomorphic K θ V) {f : X → ℂ} (hf : f ∈ holomorphicAlgebra n) :
    ∃ F ∈ holomorphicAlgebra n, F =ᵐ[g.volumeMeasure] fun x => mvfderiv Iᵣ f x (V x) := by
  let : g.volumeMeasure.IsOpenPosMeasure := g.volumeMeasure_isOpenPosMeasure
  have h (p : X) : ∃ S : Set X, IsOpen S ∧ p ∈ S ∧
      ∃ F : X → ℂ, MDifferentiableOn Iₙ C F S ∧
        F =ᵐ[g.volumeMeasure.restrict S] fun x => mvfderiv Iᵣ f x (V x) := by
    obtain ⟨S,hS,hp,hc,hs⟩ := UniformWeight.buffer_open
      (isCompact_singleton (x := p)) isOpen_univ (subset_univ _)
    exact ⟨S,hS,hp (mem_singleton _),WeakHolomorphic.action_on K B ha hdim hθ hu hw
      isOpen_univ hS hc hs (mdifferentiableOn_univ.mpr hf)⟩
  choose S hS hp F hF hae using h
  let G := fun x => F x x
  have heq (i : X) : EqOn G (F i) (S i) := by
    intro x hx
    have h : EqOn (F x) (F i) (S x ∩ S i) :=
      Measure.eqOn_open_of_ae_eq (μ := g.volumeMeasure)
        (Filter.EventuallyEq.trans
          (ae_restrict_of_ae_restrict_of_subset inter_subset_left (hae x))
          (Filter.EventuallyEq.symm
            (ae_restrict_of_ae_restrict_of_subset inter_subset_right (hae i))))
        ((hS x).inter (hS i))
        ((hF x).continuousOn.mono inter_subset_left)
        ((hF i).continuousOn.mono inter_subset_right)
    exact h ⟨hp x,hx⟩
  refine ⟨G,?_,?_⟩
  · change MDifferentiable Iₙ C G
    intro x
    exact ((hF x).mdifferentiableAt ((hS x).mem_nhds (hp x))).congr_of_eventuallyEq
      (eventuallyEq_iff_exists_mem.mpr ⟨S x,(hS x).mem_nhds (hp x),heq x⟩)
  obtain ⟨J,hJ,hc⟩ := isLindelof_univ.elim_countable_subcover S hS
    (fun x _ => mem_iUnion.mpr ⟨x,hp x⟩)
  let : Countable J := hJ.to_subtype
  have hall : ∀ᵐ x ∂g.volumeMeasure, ∀ i : J, x ∈ S i.val →
      F i.val x = mvfderiv Iᵣ f x (V x) :=
    ae_all_iff.mpr fun i => ae_imp_of_ae_restrict (hae i.val)
  filter_upwards [hall] with x hx
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hc (mem_univ x))
  exact (heq i hxi).trans (hx ⟨i,hi⟩ hxi)

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
