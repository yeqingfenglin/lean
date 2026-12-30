import KahlerRigidity.UniformWeightRank
import KahlerRigidity.UniformWeightEstimate
import KahlerRigidity.UniformWeightInterpolation
import KahlerRigidity.HighGrowthField

/-!
# Smooth weights and conditional interpolation under the dimension threshold

All geometric and growth hypotheses here are those of Theorem 1.9.
The smooth weights, dense strict positivity, compact cutoffs, mean
value estimates and the passage from a uniform weighted error bound
to exact interpolation are unconditional. Existence of holomorphic
approximants with that bound is a separate analytic step.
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
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ, E)


theorem holomorphic_mean_bound
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d)) :
    MeanBound (holomorphicAlgebra n) g.volumeMeasure n := by
  let _ := noncompact_of_threshold hsize
  let _ := proper_of_complete hc hd
  let _ := g.volumeMeasure_isLocallyFinite
  obtain ⟨a,h₁,h₂⟩ := K.uniform_volume_lower ha hdim hc hd hb hsize
  exact mean_bound (K.estimates ha (by omega) hc hd hb).2 (by omega)
    (fun f hf => (show MDifferentiable Iₙ 𝓘(ℂ,ℂ) f from hf).continuous) h₁ h₂

namespace UniformWeight

/-- The output of the weighted construction for a selected sheet of the
coordinate map. The very same weight has a pole in the limit at every
point over the selected value. -/
structure SheetData (K : ParallelComplexStructure D) (F : X → E) (x : X)
    (ψ : X → ℝ) : Prop where
  smooth : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ ψ
  compact : HasCompactSupport ψ
  bounded : ∀ z, ψ z ∈ Icc (0:ℝ) 1
  one : ψ =ᶠ[𝓝 x] fun _ => 1
  zero : ∀ y, F y = F x → y ≠ x → ψ =ᶠ[𝓝 y] fun _ => 0
  regularity : ∀ ε : ℝ, 0 < ε →
    ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ (potential (shift F (F x)) (n+1) ε)
  psh : ∀ ε : ℝ, 0 < ε → ∀ z v,
    0 ≤ K.planeTrace (potential (shift F (F x)) (n+1) ε) z v
  strict : ∃ V : Set X, IsOpen V ∧ Dense V ∧ ∀ z ∈ V, ∀ ε : ℝ, 0 < ε →
    ∀ v, v ≠ 0 → 0 < K.planeTrace (potential (shift F (F x)) (n+1) ε) z v
  estimate : ∃ M : ℝ, 0 ≤ M ∧ ∀ ε : ℝ, 0 < ε → ∀ z v,
    planeEnergy K ψ z v * Real.exp (-potential (shift F (F x)) (n+1) ε z) ≤
      M * K.planeTrace (potential (shift F (F x)) (n+1) ε) z v

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem sheet_data (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (B : GrowthFieldGenerators n d p) {x : X} (hx : x ∈ HolomorphicImage.regular B.f) :
    ∃ ψ, SheetData K B.f x ψ := by
  have ht : HolomorphicTuple K B.f := fun j => K.smooth_and_linear ha (B.coordinates j).1
  have hf := differentiable_of_coordinates B.coordinates
  obtain ⟨U,hu,he,_⟩ := inverse_branch_of_regular hf hx
  obtain ⟨ψ,hs,hc,hb,h₁,h₀,hest⟩ := cutoff_estimate K ht U he hu
  have ht' := shift_holomorphic K ht (B.f x)
  refine ⟨ψ,hs,hc,hb,h₁,h₀,fun _ hε => potential_smooth K ht' hε _,
    fun _ hε => potential_psh K ht' hε _,?_,hest (n+1)⟩
  refine ⟨_,(HolomorphicImage.regular_open hf).inter isOpen_interior,
    dense_nondegenerate K ht hdim hf B.regular,fun z hz ε hε v hv => ?_⟩
  apply potential_strict K ht' hε
  rw [column_shift K ht]
  exact (show Nondegenerate (m+1) B.f z from interior_subset hz.2) v hv

theorem interpolate_sheet (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d))
    (B : GrowthFieldGenerators n d p) {x : X} {ψ : X → ℝ} (hs : SheetData K B.f x ψ)
    {M : ℝ} (hM : 0 ≤ M) {H : ℝ → X → ℂ}
    (hh : ∀ᶠ r : ℝ in 𝓝[>] 0, H r ∈ holomorphicAlgebra n ∧
      WeightedBound g.volumeMeasure (H r - (fun z => (ψ z : ℂ)))
        (potential (shift B.f (B.f x)) (n+1) (r^2)) M) :
    ∃ f ∈ O n p (d*(n+2)-n), f x = 1 ∧ ∀ y, B.f y = B.f x → y ≠ x → f y = 0 := by
  let _ := noncompact_of_threshold hsize
  let _ := proper_of_complete hc hd
  let _ := g.volumeMeasure_isLocallyFinite
  have hm := K.holomorphic_mean_bound ha hdim hc hd hb hsize
  have hfin := K.finite_O ha hc hd (fun z v _ => K.sectional_nonneg hb z v) p (d*(n+2)-n)
  have hf : ContMDiff Iᵣ 𝓘(ℝ,E) ∞ B.f :=
    contMDiff_pi_space.mpr fun j => (K.smooth_and_linear ha (B.coordinates j).1).1
  let ψ' := fun z => (ψ z : ℂ)
  have hψ : Continuous ψ' := Complex.continuous_ofReal.comp hs.smooth.continuous
  have hcomp : HasCompactSupport ψ' := by
    refine HasCompactSupport.of_support_subset_isCompact hs.compact
      (fun z hz => subset_tsupport ψ ?_)
    exact fun he => hz (by simp [ψ',he])
  have he : ∀ q, B.f q = B.f x → ψ' =ᶠ[𝓝 q] fun _ => ψ' q := by
    intro q hq
    obtain ⟨c,hc⟩ : ∃ c, ψ =ᶠ[𝓝 q] fun _ => c := by
      by_cases h : q = x
      · subst q
        exact ⟨1,hs.one⟩
      exact ⟨0,hs.zero q hq h⟩
    exact hc.mono fun z hz => congrArg Complex.ofReal (hz.trans hc.eq_of_nhds.symm)
  obtain ⟨f,hf',ht⟩ := exact_interpolation hm
    (fun u hu => (show MDifferentiable Iₙ 𝓘(ℂ,ℂ) u from hu).continuous) hfin
    (fun j => (mem_growthSpace.mp (B.coordinates j)).2) (fun z => smooth_control hd z (hf z))
    hψ hcomp he hM hh
  refine ⟨f,hf',?_,fun y hy hy' => ?_⟩
  · simpa [ψ',hs.one.eq_of_nhds] using ht x rfl
  · simpa [ψ',(hs.zero y hy hy').eq_of_nhds] using ht y hy

end UniformWeight

end KahlerRigidity.Liu.ParallelComplexStructure
