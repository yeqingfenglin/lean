import KahlerRigidity.DomainBoundary
import KahlerRigidity.DomainSmooth
import KahlerRigidity.DomainSublevel
import KahlerRigidity.AtlasInverse

/-!
# Holomorphic approximation in a strictly pseudoconvex sublevel

On a smaller subdomain where the defining function is at least 1/20
the boundary factor costs at most 20⁴. This bound does not involve any
derivatives of the defining function or of the cutoff near the boundary.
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


variable [ProperSpace X] {η φ c d : X → ℝ} {r : ℝ} {U Ω : Set X}

theorem local_weighted_estimate
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n) (hb : K.NonnegativeBisectional)
    (hr : 0 < r) (hφ : ContMDiff Iᵣ R ∞ φ) (hη : ContMDiff Iᵣ R ∞ η)
    (hc : ContMDiff Iᵣ R ∞ c) (hd : ContMDiff Iᵣ R ∞ d)
    (hΩ : Ω = {x | 0 < η x}) (hcp : IsCompact (closure Ω)) (hp : ∀ x ∈ Ω, η x ≤ 1)
    (hpsh : ∀ x ∈ Ω, ∀ v, 0 ≤ K.planeTrace φ x v)
    (hs : ∀ x ∈ Ω, ∀ v, K.planeTrace η x v ≤ -(r^2)⁻¹ * g.inner x v v)
    (hU : IsOpen U) (he : ∀ x ∈ closure U, 1/20 ≤ η x) :
    ∃ f : X → ℂ, MDifferentiableOn Iₙ JC f U ∧
      IntegrableOn (fun x => ‖f x - ((c x : ℂ) + Complex.I * d x)‖^2 * Real.exp (-φ x))
        U g.volumeMeasure ∧
      (∫ x in U, ‖f x - ((c x : ℂ) + Complex.I * d x)‖^2 * Real.exp (-φ x) ∂g.volumeMeasure) ≤
        (20^4 * 2) * r^2 * ∫ x in Ω, g.inner x (dbar K c d x) (dbar K c d x) *
          Real.exp (-φ x) ∂g.volumeMeasure := by
  have hpo (x) (hx : x ∈ Ω) : 0 < η x := by rwa [hΩ] at hx
  have ho : IsOpen Ω := by rw [hΩ]; exact isOpen_lt continuous_const hη.continuous
  have hsub : closure U ⊆ Ω := by
    rw [hΩ]
    exact fun x hx => lt_of_lt_of_le (by norm_num) (he x hx)
  have hcl : IsCompact (closure U) :=
    hcp.of_isClosed_subset isClosed_closure (hsub.trans subset_closure)
  obtain ⟨H,hH,hbound⟩ := sublevel_solution K hr hφ hη hc hd ho hcp
    (fun x hx => ⟨hpo x hx,hp x hx⟩) hpsh hs (K.ricci_nonneg hb)
  have hlo : ContMDiffOn Iᵣ R ∞ (fun x => Real.log (η x)) Ω := by
    intro x hx
    exact ((Real.contDiffAt_log.mpr (hpo x hx).ne').comp_contMDiffAt
      (hη x)).contMDiffWithinAt
  obtain ⟨u,heu,hu,hl⟩ := hH.smooth_interior K (Nat.succ_pos _) ho
    (hφ.contMDiffOn.sub (contMDiffOn_const.mul hlo)) (contMDiffOn_const.mul hlo)
    (boundary_log D hη hΩ hcp) hU hcl hsub
  have hψ : Continuous (fun x => (c x : ℂ) + Complex.I * d x) :=
    (Complex.continuous_ofReal.comp hc.continuous).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hd.continuous))
  have hi : IntegrableOn (fun x => ‖u x - ((c x : ℂ) + Complex.I * d x)‖^2 * Real.exp (-φ x))
      U g.volumeMeasure :=
    ((((hu.continuous.sub hψ).norm.pow 2).mul
      hφ.continuous.neg.rexp).continuousOn.integrableOn_compact hcl).mono_set subset_closure
  refine ⟨u,K.holomorphic_of_smooth_and_linear_on ha hdim hU hu.contMDiffOn hl,hi,?_⟩
  exact (boundary_error_on hU.measurableSet (subset_closure.trans hsub)
    (fun x hx => he x (subset_closure hx)) hbound heu hi).trans_eq (by ring)

end KahlerRigidity.Liu.ParallelComplexStructure
