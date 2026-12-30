import KahlerRigidity.DomainClosed
import KahlerRigidity.WeightedInterior

/-!
# Interior elliptic regularity for weighted solutions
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

theorem DomainSolution.harmonic (hm : 0 < m) {f : X → ℂ} (h : DomainSolution K Ω θ β f)
    (ho : IsOpen Ω) (hθ : ContMDiffOn Iᵣ R ∞ θ Ω) (hβ : ContMDiffOn Iᵣ R ∞ β Ω)
    (hcut : BoundaryCutoffs D Ω β) :
    WeakHarmonicOn D Ω (fun x => (f x).re) ∧ WeakHarmonicOn D Ω (fun x => (f x).im) := by
  have h0 : ContMDiff Iᵣ R ∞ (fun _ : X => (0 : ℝ)) := contMDiff_const
  have c0 : HasCompactSupport (fun _ : X => (0 : ℝ)) := by
    exact HasCompactSupport.of_support_subset_isCompact isCompact_empty fun _ hx => (hx rfl).elim
  have he (x : X) : D.laplacian (fun _ => 0) x = 0 := by
    simpa using D.laplacian_const_mul 0 (fun _ => 1) x
  constructor
  · intro a ha ca sa
    have h := h.closed K hm ho hθ hβ hcut (dbar_smooth K ha h0) (dbar_support K ca c0)
      (support_dbar_test K (⟨a,ha,ca,sa⟩ : EnergyTest D Ω) ⟨_,h0,c0,by simp⟩)
    rw [pairing_laplacian K _ _ ha h0] at h
    simpa only [he,mul_zero,add_zero,neg_eq_zero] using h
  · intro b hb cb sb
    have h := h.closed K hm ho hθ hβ hcut (dbar_smooth K h0 hb) (dbar_support K c0 cb)
      (support_dbar_test K (⟨_,h0,c0,by simp⟩ : EnergyTest D Ω) ⟨b,hb,cb,sb⟩)
    rw [pairing_laplacian K _ _ h0 hb] at h
    simpa only [he,mul_zero,zero_add,neg_eq_zero] using h

theorem DomainSolution.components (hm : 0 < m) {f : X → ℂ} (h : DomainSolution K Ω θ β f)
    (ho : IsOpen Ω) (hθ : ContMDiffOn Iᵣ R ∞ θ Ω) (hβ : ContMDiffOn Iᵣ R ∞ β Ω)
    (hcut : BoundaryCutoffs D Ω β)
    {W : Set X} (hW : IsOpen W) (hc : IsCompact (closure W)) (hs : closure W ⊆ Ω) :
    ∃ a b : X → ℝ, ContMDiffOn Iᵣ R ∞ a W ∧ ContMDiffOn Iᵣ R ∞ b W ∧
      (a =ᵐ[g.volumeMeasure.restrict W] fun z => (f z).re) ∧
      (b =ᵐ[g.volumeMeasure.restrict W] fun z => (f z).im) := by
  obtain ⟨hr,hi⟩ := h.harmonic K hm ho hθ hβ hcut
  obtain ⟨U,hU,hsub,hc',hs'⟩ := buffer_open hc ho hs
  obtain ⟨Φ,G,hΦ,_,eG,hG,he⟩ := h.localize K ho hθ hβ hc' hs'
  obtain ⟨u,v,hv⟩ := he.energy_lift K hm hΦ hG hU hc' hc hsub
  have h₁ : W ⊆ U := subset_closure.trans hsub
  have h₂ : W ⊆ Ω := subset_closure.trans hs
  have heq : ∀ᵐ z ∂g.volumeMeasure.restrict W, toL2 D U u z = (f z).re ∧
      toL2 D U v z = (f z).im := by
    filter_upwards [hv.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem hW.measurableSet] with z hz hw
    have h' := hz (subset_closure hw)
    rwa [eG (h₁ hw)] at h'
  obtain ⟨a,ha,ea⟩ := interior_harmonic_representative hm hW h₁ u
    (f := fun z => (f z).re) (fun y hy cy sy => hr y hy cy (sy.trans h₂))
    (heq.mono fun _ h => h.1)
  obtain ⟨b,hb,eb⟩ := interior_harmonic_representative hm hW h₁ v
    (f := fun z => (f z).im) (fun y hy cy sy => hi y hy cy (sy.trans h₂))
    (heq.mono fun _ h => h.2)
  exact ⟨a,b,ha,hb,ea,eb⟩

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
