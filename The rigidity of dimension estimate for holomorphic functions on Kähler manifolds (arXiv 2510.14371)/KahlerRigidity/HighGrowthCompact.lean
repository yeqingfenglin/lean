import KahlerRigidity.HighGrowthSeparation
import KahlerRigidity.HighGrowthCoordinates
import KahlerRigidity.CheegerColding.ProperCoordinates

/-!
# A common degree on compact subsets

Local polynomial-growth charts control the diagonal in a product of
compact sets. Separation by scalar functions controls its complement.
The open-cover argument selects a single growth space.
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


open HolomorphicImage

/-- The degree bound controls both separation and the differential
on the given compact set. -/
theorem high_growth_on_compact
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d))
    {S : Set X} (hS : IsCompact S) :
    ∃ e : ℕ,
      (∀ x ∈ S, ∀ y ∈ S, (∀ f ∈ O n p e, f x = f y) → x = y) ∧
      ∀ q ∈ S, ∃ F : X → E, (∀ i, (fun x => F x i) ∈ O n p e) ∧
        MDifferentiable Iₙ Iₙ F ∧ q ∈ regular F := by
  let U : ℕ → Set (X × X) := fun e =>
    {z | (∀ f ∈ O n p e, f z.1 = f z.2) → z.1 = z.2}
  let V : ℕ → Set X := fun e =>
    {q | ∃ F : X → E, (∀ i, (fun x => F x i) ∈ O n p e) ∧
      MDifferentiable Iₙ Iₙ F ∧ q ∈ regular F}
  have hm : Monotone U := by
    intro i j hij z hz h
    exact hz (fun f hf => h f (growth_mono hij hf))
  have hn : Monotone V := by
    rintro i j hij q ⟨F,hF,h₁,h₂⟩
    exact ⟨F,fun i => growth_mono hij (hF i),h₁,h₂⟩
  have hc₁ : S ×ˢ S ⊆ ⋃ i, interior (U i) := by
    rintro ⟨x,y⟩ _
    by_cases h : x = y
    · subst y
      obtain ⟨e,F,hF,hhol,hreg,_⟩ := K.high_growth_coordinates_at ha hdim hc hd hb hsize x
      obtain ⟨a,hx,he,_⟩ := inverse_branch_of_regular hhol hreg
      refine mem_iUnion.mpr ⟨e,mem_interior_iff_mem_nhds.mpr ?_⟩
      refine mem_of_superset ((a.open_source.prod a.open_source).mem_nhds
        (show (x,x) ∈ a.source ×ˢ a.source from ⟨hx,hx⟩)) ?_
      rintro ⟨u,v⟩ ⟨hu,hv⟩ h
      have hf : F u = F v := funext fun i => h _ (hF i)
      exact a.injOn hu hv ((he hu).symm.trans (hf.trans (he hv)))
    · obtain ⟨e,f,hf,hx,hy⟩ := K.high_growth_separates ha hdim hc hd hb hsize h
      have hcont := (K.smooth_and_linear ha hf.1).1.continuous
      have ho : IsOpen {z : X × X | f z.1 ≠ f z.2} :=
        isOpen_ne_fun (hcont.comp continuous_fst) (hcont.comp continuous_snd)
      have hxy : (x,y) ∈ {z : X × X | f z.1 ≠ f z.2} := by simp [hx,hy]
      refine mem_iUnion.mpr ⟨e,mem_interior_iff_mem_nhds.mpr ?_⟩
      exact mem_of_superset (ho.mem_nhds hxy) (fun z hz h => (hz (h f hf)).elim)
  have hc₂ : S ⊆ ⋃ i, interior (V i) := by
    intro x _
    obtain ⟨e,F,hF,hhol,hreg,_⟩ := K.high_growth_coordinates_at ha hdim hc hd hb hsize x
    refine mem_iUnion.mpr ⟨e,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact mem_of_superset ((regular_open hhol).mem_nhds hreg)
      (fun z hz => ⟨F,hF,hhol,hz⟩)
  obtain ⟨i,hi⟩ := (hS.prod hS).elim_directed_cover (fun i => interior (U i))
    (fun _ => isOpen_interior) hc₁
    (fun i j => ⟨max i j,interior_mono (hm (le_max_left i j)),
      interior_mono (hm (le_max_right i j))⟩)
  obtain ⟨j,hj⟩ := hS.elim_directed_cover (fun i => interior (V i))
    (fun _ => isOpen_interior) hc₂
    (fun i j => ⟨max i j,interior_mono (hn (le_max_left i j)),
      interior_mono (hn (le_max_right i j))⟩)
  refine ⟨max i j,fun x hx y hy => ?_,fun q hq => ?_⟩
  · exact hm (le_max_left i j) (interior_subset (hi (show (x,y) ∈ S ×ˢ S from ⟨hx,hy⟩)))
  · exact hn (le_max_right i j) (interior_subset (hj hq))

end KahlerRigidity.Liu.ParallelComplexStructure
