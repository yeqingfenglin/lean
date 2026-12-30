import KahlerRigidity.DomainWeak
import KahlerRigidity.WeightedEnergy

/-!
# Local energy representatives for solutions on a domain

For any precompact open subset only the weights near its closure are
needed. Replacing them by smooth extensions permits the use of the
local Dirichlet energy estimates.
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


theorem halfWeight_add {Y : Type*} (θ β : Y → ℝ) (x : Y) :
    halfWeight (θ + β) x = halfWeight θ x * halfWeight β x := by
  simp only [halfWeight,Pi.add_apply,← Real.exp_add]
  congr 1
  ring

variable [SecondCountableTopology X]

theorem DomainSolution.localize {H : X → ℂ} (h : DomainSolution K Ω θ β H)
    (ho : IsOpen Ω) (hθ : ContMDiffOn Iᵣ R ∞ θ Ω) (hβ : ContMDiffOn Iᵣ R ∞ β Ω)
    {U : Set X} (hc : IsCompact (closure U)) (hs : closure U ⊆ Ω) :
    ∃ (Φ : X → ℝ) (G : X → ℂ), ContMDiff Iᵣ R ∞ Φ ∧ EqOn Φ θ U ∧ EqOn G H U ∧
      MemLp (fun x => halfWeight Φ x • G x) 2 g.volumeMeasure ∧ WeakEquationOn K U Φ G := by
  obtain ⟨Φ,hΦ,_,eΦ⟩ := weight_extension ho hθ hc hs
  obtain ⟨B,hB,cB,eB⟩ := weight_extension ho hβ hc hs
  let u := fun x => halfWeight (θ - β) x • H x
  let G := fun x => (halfWeight (Φ - B) x)⁻¹ • u x
  have eqG : EqOn G H U := by
    intro x hx
    have he : halfWeight (Φ - B) x = halfWeight (θ - β) x := by
      rw [halfWeight,halfWeight,Pi.sub_apply,Pi.sub_apply,(eΦ x (subset_closure hx)).self_of_nhds,
        (eB x (subset_closure hx)).self_of_nhds]
    unfold G u
    rw [he,inv_smul_smul₀ (halfWeight_pos _ _).ne']
  refine ⟨Φ,G,hΦ,fun x hx => (eΦ x (subset_closure hx)).self_of_nhds,eqG,?_,?_⟩
  · have he (x : X) : halfWeight Φ x • G x = halfWeight B x • u x := by
      have ht : halfWeight Φ x = halfWeight B x * halfWeight (Φ-B) x := by
        rw [←halfWeight_add, add_comm B, sub_add_cancel]
      rw [ht,mul_smul]
      unfold G
      rw [smul_inv_smul₀ (halfWeight_pos _ _).ne']
    simp_rw [he]
    obtain ⟨M,hM⟩ := cB.exists_bound_of_continuous hB.continuous
    have hu : MemLp u 2 g.volumeMeasure := h.bound
    refine hu.of_le_mul (c := Real.exp (M/2))
      ((halfWeight_continuous hB.continuous).aestronglyMeasurable.smul hu.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (halfWeight_pos _ _)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hb := hM x
    rw [Real.norm_eq_abs] at hb
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hb).1])
  · intro a b ha hb ca cb sa sb
    have hsub : tsupport (dbar K a b) ⊆ U :=
      support_dbar_test K (⟨a,ha,ca,sa⟩ : EnergyTest D U) ⟨b,hb,cb,sb⟩
    have hs' : U ⊆ Ω := subset_closure.trans hs
    have h₁ := h.equation ⟨a,ha,ca,sa.trans hs'⟩ ⟨b,hb,cb,sb.trans hs'⟩
    refine Eq.trans ?_ h₁
    apply integral_congr_ae
    filter_upwards with x
    rw [weightedLaplacian_congr K ha hb (fun y hy => eΦ y (subset_closure (hsub hy)))]
    by_cases hx : x ∈ U
    · rw [eqG hx,(eΦ x (subset_closure hx)).self_of_nhds]
    simp [weightedLaplacian_eq_zero_off K θ ha hb (fun hz => hx (hsub hz))]

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
