import KahlerRigidity.HighGrowthJets

/-!
# Separation on the whole manifold

This includes critical points and points over the discriminant locus
of any chosen polynomial-growth projection.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding UniformWeight

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ, E)


local notation "JC" => 𝓘(ℂ, ℂ)

theorem separates_finite_of_control
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hctrl : K.JetControl n p)
    (x : X) {S : Set X} (hS : S.Finite) (hx : x ∉ S) :
    ∃ e : ℕ, ∃ f ∈ O n p e, f x = 1 ∧ ∀ y ∈ S, f y = 0 := by
  obtain ⟨V,U,hV,hU,hSV,hxU,hdis⟩ := hS.isCompact.separation_of_notMem hx
  let ψ := U.indicator (fun _ : X => (1 : ℂ))
  have hone {q : X} (hq : q ∈ U) : ψ =ᶠ[𝓝 q] fun _ => 1 :=
    (hU.eventually_mem hq).mono fun _ hz => Set.indicator_of_mem hz _
  have hzero {q : X} (hq : q ∈ V) : ψ =ᶠ[𝓝 q] fun _ => 0 :=
    (hV.eventually_mem hq).mono fun _ hz =>
      Set.indicator_of_notMem (fun hn => Set.disjoint_left.mp hdis hz hn) _
  have hhol : MDifferentiableOn Iₙ JC ψ (U ∪ V) := by
    rintro q (hq|hq)
    · exact (mdifferentiableAt_const.congr_of_eventuallyEq (hone hq)).mdifferentiableWithinAt
    · exact (mdifferentiableAt_const.congr_of_eventuallyEq (hzero hq)).mdifferentiableWithinAt
  have hs : insert x S ⊆ U ∪ V := insert_subset (Or.inl hxU) (hSV.trans subset_union_right)
  obtain ⟨e,H,hH,h⟩ := K.jets_of_control ha hdim hc hd hb hctrl (hS.insert x)
    (hU.union hV) hs hhol
  exact ⟨e,H,hH,((h x (mem_insert _ _)).1.trans (hone hxU).eq_of_nhds),
    fun y hy => (h y (mem_insert_of_mem x hy)).1.trans (hzero (hSV hy)).eq_of_nhds⟩

theorem high_growth_separates_finite
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d))
    (x : X) {S : Set X} (hS : S.Finite) (hx : x ∉ S) :
    ∃ e : ℕ, ∃ f ∈ O n p e, f x = 1 ∧ ∀ y ∈ S, f y = 0 :=
  K.separates_finite_of_control ha hdim hc hd hb
    (K.jet_control_of_threshold ha hdim hc hd hb hsize) x hS hx

theorem separates_of_control
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hctrl : K.JetControl n p)
    {x y : X} (hxy : x ≠ y) :
    ∃ e : ℕ, ∃ f ∈ O n p e, f x = 1 ∧ f y = 0 := by
  obtain ⟨e,H,hH,hx,hy⟩ := K.separates_finite_of_control ha hdim hc hd hb hctrl x
    (finite_singleton y) hxy
  exact ⟨e,H,hH,hx,hy y (mem_singleton _)⟩

theorem high_growth_separates
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d))
    {x y : X} (hxy : x ≠ y) :
    ∃ e : ℕ, ∃ f ∈ O n p e, f x = 1 ∧ f y = 0 :=
  K.separates_of_control ha hdim hc hd hb
    (K.jet_control_of_threshold ha hdim hc hd hb hsize) hxy

end KahlerRigidity.Liu.ParallelComplexStructure
