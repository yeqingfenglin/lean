import KahlerRigidity.JetControl
import KahlerRigidity.JetApproximation
import KahlerRigidity.JetConvergence
import KahlerRigidity.JetExponential
import KahlerRigidity.JetPoles

/-!
# Interpolation by polynomial-growth holomorphic functions

One perturbation of the strictly plurisubharmonic weight for each
point prescribes a first jet there. The cutoff datum can be any
smooth compactly supported function holomorphic near the finite set.
All the approximants belong to the same finite-dimensional space.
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


local notation "IC" => 𝓘(ℝ, ℂ)
local notation "JC" => 𝓘(ℂ, ℂ)
local notation "R" => 𝓘(ℝ, ℝ)

theorem interpolation_of_control
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hctrl : K.JetControl n p)
    {S : Set X} (hS : S.Finite)
    {ψ : X → ℂ} (hψ : ContMDiff Iᵣ IC ∞ ψ) (cψ : HasCompactSupport ψ)
    (hhol : ∀ q ∈ S, ∀ᶠ z in 𝓝 q, MDifferentiableAt Iₙ JC ψ z) :
    ∃ e : ℕ, ∃ f ∈ O n p e, ∀ q ∈ S, f q = ψ q ∧ mvfderiv Iᵣ f q = mvfderiv Iᵣ ψ q := by
  let _ := hctrl.noncompact
  let _ := proper_of_complete hc hd
  let _ := g.volumeMeasure_isLocallyFinite
  obtain ⟨W,A,B,hW,hg,ht⟩ := hctrl.weight
  let T := tsupport (dbar K (fun y => (ψ y).re) (fun y => (ψ y).im))
  have hs : S ⊆ Tᶜ := fun q hq => off_dbar_support K ha (hhol q hq)
  obtain ⟨a,b,φ,ha',hφ,hp⟩ := simultaneous_poles K ha hdim hc hd hW ht (n+2)
    hS (isClosed_tsupport _).isOpen_compl hs
  obtain ⟨M,hM,happ⟩ := K.complex_weighted_approximation ha hdim hc hd hb
    hW ht (F := fun x => a * W x) (continuous_const.mul hW.continuous) hψ cψ
  have hsol (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 1) := by
    obtain ⟨h₁,h₂,h₃,_⟩ := hφ r hr
    exact happ (φ r) h₁ h₂ (fun x hx => (h₃ x (notMem_compl_iff.mpr hx)).ge)
  choose! H hH hbound using hsol
  have hnear : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
      with r hr hr'
    exact ⟨hr,le_of_lt hr'⟩
  obtain ⟨e,N,hN,hpoly⟩ := polynomial_exponential ha' hg b
  obtain ⟨a₀,ha₀,hlower⟩ := hctrl.lower
  have hm : MeanBound (holomorphicAlgebra n) g.volumeMeasure n :=
    mean_bound (K.estimates ha (by omega) hc hd hb).2 (by omega)
      (fun f hf => (show MDifferentiable Iₙ JC f from hf).continuous) ha₀ hlower
  refine ⟨e-n,jet_interpolate (K.finite_O ha hc hd (fun z v _ => K.sectional_nonneg hb z v) p (e-n))
    (fun f hf => (K.smooth_and_linear ha (mem_growthSpace.mp hf).1).1)
    (H := H) ?_ ?_⟩
  · filter_upwards [hnear] with r hr
    refine mem_growthSpace.mpr ⟨hH r hr,polynomial_of_weighted hm (hH r hr)
      (K.smooth_and_linear ha (hH r hr)).1.continuous hψ.continuous cψ
      (hbound r hr) hM hN (fun z => ?_)⟩
    exact (Real.exp_le_exp.mpr ((hφ r hr).2.2.2 z)).trans (hpoly z)
  · intro q hq
    exact K.jet_tendsto_of_lower ha hdim hc hd hb hctrl.lower hψ (hhol q hq) hM
      (hnear.mono fun r hr => ⟨hH r hr,hbound r hr⟩)
      (pole_exponential hW.continuous ha' (hp q hq))

theorem polynomial_interpolation
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d))
    {S : Set X} (hS : S.Finite)
    {ψ : X → ℂ} (hψ : ContMDiff Iᵣ IC ∞ ψ) (cψ : HasCompactSupport ψ)
    (hhol : ∀ q ∈ S, ∀ᶠ z in 𝓝 q, MDifferentiableAt Iₙ JC ψ z) :
    ∃ e : ℕ, ∃ f ∈ O n p e, ∀ q ∈ S, f q = ψ q ∧ mvfderiv Iᵣ f q = mvfderiv Iᵣ ψ q :=
  K.interpolation_of_control ha hdim hc hd hb
    (K.jet_control_of_threshold ha hdim hc hd hb hsize) hS hψ cψ hhol

end KahlerRigidity.Liu.ParallelComplexStructure
