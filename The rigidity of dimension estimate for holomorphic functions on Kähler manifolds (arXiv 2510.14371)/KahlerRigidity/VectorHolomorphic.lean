import KahlerRigidity.VectorHolomorphicAtlas

/-!
# Holomorphic derivations from distributional tangent fields

The operator is specified on all holomorphic functions, without a
growth assumption. A single real tangent vector represents its action
at a point simultaneously for every holomorphic function.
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

variable [ProperSpace X] [ConnectedSpace X]

/-- Holomorphic chart contractions have simultaneous representatives
on a common neighborhood of the chart center. -/
theorem WeakHolomorphic.chart (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (B : MeasurableFrame g) (hθ : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ θ)
    (hu : MemLp (B.weighted θ V) 2 g.volumeMeasure)
    (hw : WeakHolomorphic K θ V) (p : X) :
    let c := chartAt E p
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ U ⊆ c.source ∧ ∃ F : X → E, ContinuousOn F U ∧
      F =ᵐ[g.volumeMeasure.restrict U] fun x => mvfderiv Iᵣ c x (V x) := by
  intro c
  have hp : p ∈ c.source := mem_chart_source _ _
  obtain ⟨U,hU,hpU,hC,hs⟩ := UniformWeight.buffer_open
    (isCompact_singleton (x := p)) c.open_source (singleton_subset_iff.mpr hp)
  have hc : MDifferentiableOn Iₙ Iₙ c c.source := (mdifferentiable_chart (I:=Iₙ) p).1
  have hi (i : Fin n) : MDifferentiableOn Iₙ C (fun x => c x i) c.source :=
    (differentiable_apply i).mdifferentiable.comp_mdifferentiableOn hc
  choose F hF he using fun i => WeakHolomorphic.action_on K B ha hdim hθ hu hw
    c.open_source hU hC hs (hi i)
  refine ⟨U,hU,hpU (mem_singleton p),subset_closure.trans hs,
    fun x i => F i x,continuousOn_pi.mpr fun i => (hF i).continuousOn,?_⟩
  have h : ∀ᵐ x ∂g.volumeMeasure.restrict U, ∀ i : Fin n,
      F i x = mvfderiv Iᵣ (fun y => c y i) x (V x) := ae_all_iff.mpr he
  filter_upwards [h,ae_restrict_mem hU.measurableSet] with x hx hxU
  funext i
  rw [hx i]
  let P : E →L[ℝ] ℂ := ContinuousLinearMap.proj i
  change mvfderiv Iᵣ (P ∘ c) x (V x) = P (mvfderiv Iᵣ c x (V x))
  have hr := K.contMDiffAt_chart_of_holomorphic ha c hc (hs (subset_closure hxU))
  have hP : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) P (c x) := P.differentiableAt.mdifferentiableAt
  unfold mvfderiv
  rw [mfderiv_comp _ hP (hr.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,
    ContinuousLinearMap.fderiv]
  rfl

theorem holomorphic_operator (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (B : MeasurableFrame g) (hθ : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ θ)
    (hu : MemLp (B.weighted θ V) 2 g.volumeMeasure)
    (hweak : WeakHolomorphic K θ V) :
    ∃ L : Module.End ℂ (X → ℂ),
      (∀ f ∈ holomorphicAlgebra n, L f ∈ holomorphicAlgebra n) ∧
      (∀ f ∈ holomorphicAlgebra n, ∀ᵐ x ∂g.volumeMeasure, L f x = mvfderiv Iᵣ f x (V x)) ∧
      (∀ x, ∃ v : TX x, ∀ f ∈ holomorphicAlgebra n, L f x = mvfderiv Iᵣ f x v) := by
  let : g.volumeMeasure.IsOpenPosMeasure := g.volumeMeasure_isOpenPosMeasure
  have h (x : X) : ∃ v : TX x, ∀ f ∈ holomorphicAlgebra n, ∀ F ∈ holomorphicAlgebra n,
      (F =ᵐ[g.volumeMeasure] fun y => mvfderiv Iᵣ f y (V y)) →
      F x = mvfderiv Iᵣ f x v := by
    obtain ⟨U,ho,hx,hs,H,hH,he⟩ := WeakHolomorphic.chart K ha hdim B hθ hu hweak x
    obtain ⟨v,hv⟩ := chart_tangent K ha hdim x ho hx hs hH he
    refine ⟨v,fun f hf F hF e => hv f hf F ?_ (e.filter_mono (ae_mono Measure.restrict_le_self))⟩
    exact (K.smooth_and_linear ha hF).1.continuous.continuousOn
  choose W hW using h
  obtain ⟨L,hL⟩ := extend_action K ha W
  have hl (f : X → ℂ) (hf : f ∈ holomorphicAlgebra n) :
      L f ∈ holomorphicAlgebra n ∧
      ∀ᵐ x ∂g.volumeMeasure, L f x = mvfderiv Iᵣ f x (V x) := by
    obtain ⟨F,hF,e⟩ := WeakHolomorphic.action_global K B ha hdim hθ hu hweak hf
    have h : L f = F := funext fun x => (hL f hf x).trans (hW x f hf F hF e).symm
    rw [h]
    exact ⟨hF,e⟩
  exact ⟨L,fun f hf => (hl f hf).1,fun f hf => (hl f hf).2,
    fun x => ⟨W x,fun f hf => hL f hf x⟩⟩

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
