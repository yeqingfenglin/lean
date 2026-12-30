import KahlerRigidity.DomainEnergy
import KahlerRigidity.WeightedCaccioppoli

/-!
# Vanishing of the antiholomorphic derivative in the interior

Cutoffs need to have small gradient only after multiplication by the
boundary weight. The weak solution itself has finite mass with the
correspondingly stronger weight.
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
local notation "H" => (EuclideanSpace ℝ (Fin m))
set_option quotPrecheck false in
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
set_option quotPrecheck false in
local notation "IT" => ((𝓡 m).prod 𝓘(ℝ, H))


variable {φ β θ a b c d : X → ℝ}


def BoundaryCutoffs (D : LeviCivitaData g) (Ω : Set X) (β : X → ℝ) : Prop :=
  ∀ S : Set X, IsCompact S → S ⊆ Ω → ∀ ε : ℝ, 0 < ε →
    ∃ χ : X → ℝ, ContMDiff Iᵣ R ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      (∀ z ∈ S, χ z = 1) ∧ ∀ z ∈ tsupport χ,
      g.inner z (D.gradient χ z) (D.gradient χ z) * Real.exp (-β z) ≤ ε

variable [ProperSpace X] [PreconnectedSpace X]

theorem DomainSolution.closed (hm : 0 < m) {w : X → ℂ} (h : DomainSolution K Ω θ β w)
    (ho : IsOpen Ω) (hθ : ContMDiffOn Iᵣ R ∞ θ Ω) (hβ : ContMDiffOn Iᵣ R ∞ β Ω)
    (hcut : BoundaryCutoffs D Ω β)
    {Z : TM} (hZ : ContMDiff Iᵣ IT ∞ (T% Z)) (cZ : HasCompactSupport Z) (sZ : tsupport Z ⊆ Ω) :
    pairing K (fun _ => 0) Z (fun z => (w z).re) (fun z => (w z).im) = 0 := by
  let Q := fun z => ‖w z‖^2 * Real.exp (-(θ - β) z)
  have hi : Integrable Q g.volumeMeasure := by
    have hi' := (memLp_two_iff_integrable_sq_norm h.bound.aestronglyMeasurable).mp h.bound
    change Integrable (fun x => ‖halfWeight (θ - β) x • w x‖^2) g.volumeMeasure at hi'
    simpa only [halfWeight_norm] using hi'
  obtain ⟨Θ,hΘ,_,eΘ⟩ := weight_extension ho hθ cZ.isCompact sZ
  let A := ∫ z, Q z ∂g.volumeMeasure
  let B := form g (fun z => -Θ z) Z Z
  have ht : Tendsto (fun ε : ℝ => 2 * (ε*A) * B) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (((hid.mul_const A).const_mul 2).mul_const B)
  refine eq_zero_of_pow_eq_zero (le_antisymm ?_ (sq_nonneg _))
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  obtain ⟨χ,hχ,cχ,sχ,h₁,hg⟩ := hcut _ cZ.isCompact sZ ε hε
  obtain ⟨U,hU,hsub,hc,hs⟩ := buffer_open cχ.isCompact ho sχ
  obtain ⟨Φ,G,hΦ,eΦ,eG,hG,he⟩ := h.localize K ho hθ hβ hc hs
  obtain ⟨u,v,hv⟩ := he.energy_lift K hm hΦ hG hU hc cχ.isCompact hsub
  have regχ : ContMDiff Iᵣ R ∞ (fun z => g.inner z (D.gradient χ z) (D.gradient χ z)) := fun z =>
    (inner_reg g (Eventually.of_forall (D.contMDiff_gradient hχ))
      (Eventually.of_forall (D.contMDiff_gradient hχ)) (x := z)).self_of_nhds
  obtain ⟨M,hM⟩ := cχ.isCompact.exists_bound_of_continuousOn regχ.continuous.continuousOn
  have hb (z) : g.inner z (D.gradient χ z) (D.gradient χ z) ≤ |M| := by
    by_cases hz : z ∈ tsupport χ
    · exact (le_abs_self _).trans ((hM z hz).trans (le_abs_self _))
    rw [D.gradient_eq_zero_of_notMem_tsupport hz]
    simp
  have hcost (z : X) (hz : z ∈ tsupport χ) :
      ‖G z‖^2 * g.inner z (D.gradient χ z) (D.gradient χ z) *
        Real.exp (-Φ z) ≤ ε * Q z := by
    rw [eG (hsub hz),eΦ (hsub hz)]
    unfold Q
    have hx : Real.exp (-θ z) = Real.exp (-β z) * Real.exp (-(θ-β) z) := by
      rw [← Real.exp_add,Pi.sub_apply]
      congr 1
      ring
    rw [hx]
    have hh := mul_le_mul_of_nonneg_right (hg z hz)
      (show 0 ≤ ‖w z‖^2 * Real.exp (-(θ - β) z) by positivity)
    linarith only [hh]
  have hh := local_caccioppoli K hΦ hχ cχ he (hi.const_mul ε)
    (fun z => by unfold Q; positivity) hcost hZ cZ h₁ (abs_nonneg M) hc hsub hb u v hv
  have hZU : tsupport Z ⊆ U := fun z hz =>
    hsub (subset_tsupport χ (show χ z ≠ 0 by rw [h₁ z hz]; norm_num))
  have hpair : pairing K (fun _ => 0) Z (fun z => (G z).re) (fun z => (G z).im) =
      pairing K (fun _ => 0) Z (fun z => (w z).re) (fun z => (w z).im) := by
    apply pairing_local K _ hZ
    exact Eventually.of_forall fun z hz => by rw [eG (hZU hz)]; exact ⟨rfl,rfl⟩
  have hform : form g (fun z => -Φ z) Z Z = B := by
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ tsupport Z
    · rw [eΦ (hZU hz),(eΘ z hz).self_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  rw [hpair,hform,integral_const_mul] at hh
  exact hh

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
