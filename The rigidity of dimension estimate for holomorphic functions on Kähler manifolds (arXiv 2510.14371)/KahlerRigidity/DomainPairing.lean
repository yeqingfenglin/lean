import KahlerRigidity.DomainCost
import KahlerRigidity.DomainWeak
import KahlerRigidity.ContactTrace

/-!
# Dual estimates with weights smooth only on a domain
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

variable [PreconnectedSpace X] [SecondCountableTopology X]

theorem domain_pairing {E : X → ℝ} (ho : IsOpen Ω)
    (hθ : ContMDiffOn Iᵣ R ∞ θ Ω) (hβ : ContMDiffOn Iᵣ R ∞ β Ω)
    (hc : ContMDiff Iᵣ R ∞ c) (hd : ContMDiff Iᵣ R ∞ d)
    (hr : ∀ x v, 0 ≤ D.ricci x v v)
    (hE : Integrable E g.volumeMeasure) (hp : ∀ x, 0 ≤ E x)
    (hl : ∀ x ∈ Ω, ∀ v, 2 * planeEnergy K β x v ≤
      K.planeTrace (θ + β) x v)
    (he : ∀ x ∈ Ω, ∀ v,
      (g.inner x (dbar K c d x) v)^2 * Real.exp (-(θ x - β x)) ≤
        E x * (K.planeTrace (θ + β) x v - 2 * planeEnergy K β x v))
    (a b : EnergyTest D Ω) :
    (∫ x, ⟪(c x : ℂ) + Complex.I * d x,weightedLaplacian K θ a b x⟫_ℝ *
      Real.exp (-θ x) ∂g.volumeMeasure)^2 ≤
      (2 * ∫ x, E x ∂g.volumeMeasure) *
        ∫ x, ‖weightedLaplacian K θ a b x‖^2 * Real.exp (-(θ + β) x) ∂g.volumeMeasure := by
  have hs := support_dbar_test K a b
  have hcomp := (dbar_support K a.hasCompactSupport b.hasCompactSupport).isCompact
  obtain ⟨Φ,hΦ,_,eΦ⟩ := weight_extension ho hθ hcomp hs
  obtain ⟨B,hB,_,eB⟩ := weight_extension ho hβ hcomp hs
  have h₁ := pairing_cost K hΦ hB a.smooth b.smooth hc hd
    a.hasCompactSupport b.hasCompactSupport hr hE hp
  have h₂ := weightedLaplacian_congr K a.smooth b.smooth eΦ
  refine le_trans (le_of_eq ?_) (le_trans (h₁ ?_ ?_) (le_of_eq ?_))
  · congr 1
    apply integral_congr_ae
    filter_upwards with x
    rw [h₂]
    by_cases hx : x ∈ tsupport (dbar K a b)
    · rw [(eΦ x hx).self_of_nhds]
    simp [weightedLaplacian_eq_zero_off K _ a.smooth b.smooth hx]
  · intro x hx v
    rw [energy_local K (eB x hx), K.planeTrace_local ((eΦ x hx).add (eB x hx))]
    exact hl x (hs hx) v
  · intro x hx v
    rw [(eΦ x hx).self_of_nhds,(eB x hx).self_of_nhds,
      energy_local K (eB x hx),K.planeTrace_local ((eΦ x hx).add (eB x hx))]
    exact he x (hs hx) v
  · congr 1
    apply integral_congr_ae
    filter_upwards with x
    rw [h₂]
    by_cases hx : x ∈ tsupport (dbar K a b)
    · rw [((eΦ x hx).add (eB x hx)).self_of_nhds]
    simp [weightedLaplacian_eq_zero_off K _ a.smooth b.smooth hx]

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
