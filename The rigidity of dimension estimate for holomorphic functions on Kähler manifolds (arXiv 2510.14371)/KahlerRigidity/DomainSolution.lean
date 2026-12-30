import KahlerRigidity.DomainPairing

/-!
# Solving the weighted equation with local tests

The dual test uses θ + β. Its geometric mean with the target weight
θ − β is θ, the weight in the equation.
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


variable [SecondCountableTopology X]

theorem domain_solution_of_pairing
    {ψ : X → ℂ} {M : ℝ} (ho : IsOpen Ω) (hθ : ContMDiffOn Iᵣ R ∞ θ Ω)
    (hβ : ContMDiffOn Iᵣ R ∞ β Ω)
    (hψ : MemLp (fun x => halfWeight (θ-β) x • ψ x) 2 g.volumeMeasure) (hM : 0 ≤ M)
    (hpair : ∀ a b : EnergyTest D Ω,
      (∫ x, ⟪ψ x,weightedLaplacian K θ a b x⟫_ℝ * Real.exp (-θ x) ∂g.volumeMeasure)^2 ≤
        M * ∫ x, ‖weightedLaplacian K θ a b x‖^2 * Real.exp (-(θ + β) x) ∂g.volumeMeasure) :
    ∃ H, DomainSolution K Ω θ β H ∧ WeightedBound g.volumeMeasure (H - ψ) (θ - β) M := by
  let τ := EnergyTest D Ω
  let T := fun (p : τ × τ) x => halfWeight (θ+β) x • weightedLaplacian K θ p.1 p.2 x
  let f := fun x => halfWeight (θ-β) x • ψ x
  have hf : MemLp f 2 g.volumeMeasure := hψ
  have hT (p) : MemLp (T p) 2 g.volumeMeasure :=
    twisted_test_memLp K ho (hθ.add hβ) hθ p.1 p.2
  have hs (t : ℝ) (p : τ × τ) : ∃ q, T q = t • T p := by
    refine ⟨(t • p.1,t • p.2),?_⟩
    funext x
    change halfWeight (θ+β) x • weightedLaplacian K θ (t • (p.1 : X → ℝ))
      (t • (p.2 : X → ℝ)) x = t • T p x
    rw [weightedLaplacian_smul K θ p.1.smooth p.2.smooth,Pi.smul_apply,smul_comm]
  have ha (p q : τ × τ) : ∃ r, T r = T p + T q := by
    refine ⟨(p.1+q.1,p.2+q.2),?_⟩
    funext x
    change halfWeight (θ+β) x • weightedLaplacian K θ ((p.1 : X → ℝ) + (q.1 : X → ℝ))
      ((p.2 : X → ℝ) + (q.2 : X → ℝ)) x = T p x + T q x
    rw [weightedLaplacian_add K θ p.1.smooth p.2.smooth q.1.smooth q.2.smooth,
      Pi.add_apply,smul_add]
  have hz : ∃ i, T i = 0 := by simpa using hs 0 (0,0)
  have hb (p : τ × τ) :
      (∫ x, ⟪f x,T p x⟫_ℝ ∂g.volumeMeasure)^2 ≤
        M * ∫ x, ‖T p x‖^2 ∂g.volumeMeasure := by
    simp only [f,T,halfWeight_twisted,halfWeight_norm]
    exact hpair p.1 p.2
  obtain ⟨u,hu,hu',ht⟩ := annihilator_approximation T hz ha hs hf
    hM hb hT
  exact ⟨_,domain_of_L2 K hu (fun a b => ht (a,b)),
    halfWeight_bound hu hf hu'⟩

theorem domain_solution [PreconnectedSpace X] {E : X → ℝ} (ho : IsOpen Ω)
    (hθ : ContMDiffOn Iᵣ R ∞ θ Ω) (hβ : ContMDiffOn Iᵣ R ∞ β Ω)
    (hc : ContMDiff Iᵣ R ∞ c) (hd : ContMDiff Iᵣ R ∞ d)
    (hm : MemLp (fun x => halfWeight (θ-β) x •
      Ω.indicator (fun x => (c x : ℂ) + Complex.I * d x) x) 2 g.volumeMeasure)
    (hr : ∀ x v, 0 ≤ D.ricci x v v)
    (hE : Integrable E g.volumeMeasure) (hp : ∀ x, 0 ≤ E x)
    (hl : ∀ x ∈ Ω, ∀ v, 2 * planeEnergy K β x v ≤
      K.planeTrace (θ + β) x v)
    (he : ∀ x ∈ Ω, ∀ v,
      (g.inner x (dbar K c d x) v)^2 * Real.exp (-(θ x - β x)) ≤
        E x * (K.planeTrace (θ + β) x v - 2 * planeEnergy K β x v)) :
    ∃ H, DomainSolution K Ω θ β H ∧
      WeightedBound g.volumeMeasure (H - Ω.indicator (fun x => (c x : ℂ) + Complex.I * d x))
        (θ - β) (2 * ∫ x, E x ∂g.volumeMeasure) := by
  refine domain_solution_of_pairing K ho hθ hβ hm
    (mul_nonneg (by norm_num) (integral_nonneg hp)) ?_
  intro a b
  refine le_trans (le_of_eq ?_) (domain_pairing K ho hθ hβ hc hd hr hE hp hl he a b)
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ω
  · rw [Set.indicator_of_mem hx]
  have h : x ∉ tsupport (dbar K a b) := fun hh => hx (support_dbar_test K a b hh)
  simp [weightedLaplacian_eq_zero_off K _ a.smooth b.smooth h]

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
