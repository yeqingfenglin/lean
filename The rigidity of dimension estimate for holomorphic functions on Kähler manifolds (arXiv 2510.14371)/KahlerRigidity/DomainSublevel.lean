import KahlerRigidity.DomainLogWeight
import KahlerRigidity.DomainSolution
import KahlerRigidity.DomainMass

/-!
# The weighted equation on a bounded strictly pseudoconvex sublevel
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


open Real
variable [ProperSpace X] [PreconnectedSpace X] {η : X → ℝ}

theorem sublevel_solution {r : ℝ} (hr : 0 < r)
    (hφ : ContMDiff Iᵣ R ∞ φ) (hη : ContMDiff Iᵣ R ∞ η)
    (hc : ContMDiff Iᵣ R ∞ c) (hd : ContMDiff Iᵣ R ∞ d)
    (hΩ : IsOpen Ω) (hcp : IsCompact (closure Ω)) (hp : ∀ x ∈ Ω, 0 < η x ∧ η x ≤ 1)
    (hpsh : ∀ x ∈ Ω, ∀ v, 0 ≤ K.planeTrace φ x v)
    (hs : ∀ x ∈ Ω, ∀ v, K.planeTrace η x v ≤ -(r^2)⁻¹ * g.inner x v v)
    (hric : ∀ x v, 0 ≤ D.ricci x v v) :
    ∃ H, DomainSolution K Ω (fun x => φ x - 6 * log (η x)) (fun x => -2 * log (η x)) H ∧
      WeightedBound g.volumeMeasure
        (H - Ω.indicator (fun x => (c x : ℂ) + Complex.I * d x))
        (boundaryWeight φ η) (2*r^2 * ∫ x in Ω,
          g.inner x (dbar K c d x) (dbar K c d x) * exp (-φ x) ∂g.volumeMeasure) := by
  let V := dbar K c d
  let W := fun x => g.inner x (V x) (V x) * exp (-φ x)
  let E := fun x => r^2 * Ω.indicator W x
  have hV := dbar_smooth K hc hd
  have hreg : ContMDiff Iᵣ R ∞ (fun z => g.inner z (V z) (V z)) := fun z =>
    (inner_reg g (Eventually.of_forall hV) (Eventually.of_forall hV) (x := z)).self_of_nhds
  have hw : Continuous W := hreg.continuous.mul hφ.continuous.neg.rexp
  have hi : IntegrableOn W Ω g.volumeMeasure :=
    (hw.continuousOn.integrableOn_compact hcp).mono_set subset_closure
  have hE : Integrable E g.volumeMeasure := (hi.integrable_indicator hΩ.measurableSet).const_mul _
  have hne (x : X) : 0 ≤ E x := mul_nonneg (sq_nonneg _)
    (Set.indicator_nonneg (fun z _ => mul_nonneg (inner_nonneg g _ _) (exp_pos _).le) _)
  have hlo : ContMDiffOn Iᵣ R ∞ (fun x => log (η x)) Ω := by
    intro x hx
    exact ((Real.contDiffAt_log.mpr (hp x hx).1.ne').comp_contMDiffAt
      (hη x)).contMDiffWithinAt
  have hθ : ContMDiffOn Iᵣ R ∞ (fun x => φ x - 6 * log (η x)) Ω :=
    hφ.contMDiffOn.sub (contMDiffOn_const.mul hlo)
  have hβ : ContMDiffOn Iᵣ R ∞ (fun x => -2 * log (η x)) Ω :=
    contMDiffOn_const.mul hlo
  have hψ : Continuous (fun x => (c x : ℂ) + Complex.I * d x) :=
    (Complex.continuous_ofReal.comp hc.continuous).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hd.continuous))
  have hl (x : X) (hx : x ∈ Ω) (v : TangentSpace Iᵣ x) :=
    boundary_weight_levi K hφ hη (hp x hx).1 (hp x hx).2 v
      (by positivity : 0 ≤ (r^2)⁻¹) (hpsh x hx v) (hs x hx v)
  have hval : 2*r^2 * (∫ x in Ω, W x ∂g.volumeMeasure) =
      2 * ∫ x, E x ∂g.volumeMeasure := by
    unfold E
    rw [integral_const_mul, integral_indicator hΩ.measurableSet,mul_assoc]
  rw [show 2*r^2 * (∫ x in Ω, g.inner x (dbar K c d x) (dbar K c d x) *
          exp (-φ x) ∂g.volumeMeasure) = 2 * ∫ x, E x ∂g.volumeMeasure from hval]
  refine domain_solution K hΩ hθ hβ hc hd
    (boundary_memLp hΩ hcp hη.continuous hφ.continuous (fun x hx => (hp x hx).1) hψ)
    hric hE hne (fun x hx v => ?_) (fun x hx v => ?_)
  · exact sub_nonneg.mp ((mul_nonneg (by positivity)
      (inner_nonneg g x v)).trans (hl x hx v))
  · apply le_trans _ (mul_le_mul_of_nonneg_left (hl x hx v) (hne x))
    change g.inner x (V x) v ^ 2 * exp (-boundaryWeight φ η x) ≤
      r^2 * Ω.indicator W x * ((r^2)⁻¹ * g.inner x v v)
    rw [boundary_exp φ (hp x hx).1, Set.indicator_of_mem hx]
    calc
      _ ≤ (g.inner x (V x) (V x) * g.inner x v v) * exp (-φ x) := by
        apply mul_le_mul (metric_cauchy g _ _ _) _ (by positivity)
          (mul_nonneg (inner_nonneg g _ _) (inner_nonneg g _ _))
        exact mul_le_of_le_one_left (exp_pos _).le
          (pow_le_one₀ (hp x hx).1.le (hp x hx).2)
      _ = _ := by unfold W; field_simp

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
