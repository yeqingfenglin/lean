import KahlerRigidity.WeightedSolution
import KahlerRigidity.WeightedCompact

/-!
# Comparing the boundary weight and the original weight
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Filter Real MeasureTheory Metric
open scoped Topology InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {X : Type*} {Ω : Set X} {η φ : X → ℝ}

def boundaryWeight (φ η : X → ℝ) : X → ℝ :=
  (fun x => φ x - 6 * log (η x)) - fun x => -2 * log (η x)

theorem boundary_exp (φ : X → ℝ) {x : X} (hp : 0 < η x) :
    exp (-boundaryWeight φ η x) = η x ^ 4 * exp (-φ x) := by
  have he : η x ^ 4 = exp (4 * log (η x)) := by
    simpa [Real.exp_log hp] using (Real.exp_nat_mul (log (η x)) 4).symm
  simp only [boundaryWeight,Pi.sub_apply]
  rw [he, ← exp_add]
  congr 1
  ring

theorem halfWeight_boundary (φ : X → ℝ) {x : X} (hp : 0 < η x) :
    halfWeight (boundaryWeight φ η) x = η x ^ 2 * halfWeight φ x := by
  apply (sq_eq_sq₀ (halfWeight_pos _ _).le
    (mul_nonneg (sq_nonneg _) (halfWeight_pos _ _).le)).mp
  rw [halfWeight_sq,mul_pow,halfWeight_sq,boundary_exp φ hp]
  ring

variable [MeasurableSpace X] {μ : Measure X}

theorem boundary_memLp [TopologicalSpace X] [T2Space X] [BorelSpace X] [IsLocallyFiniteMeasure μ]
    (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hη : Continuous η) (hφ : Continuous φ) (hp : ∀ x ∈ Ω, 0 < η x)
    {ψ : X → ℂ} (hψ : Continuous ψ) :
    MemLp (fun x => halfWeight (boundaryWeight φ η) x • Ω.indicator ψ x) 2 μ := by
  let f := fun x => (η x ^ 2 * halfWeight φ x) • ψ x
  have he : (fun x => halfWeight (boundaryWeight φ η) x • Ω.indicator ψ x) =
      Ω.indicator f := by
    funext x
    by_cases hx : x ∈ Ω
    · simp [hx,halfWeight_boundary φ (hp x hx),f]
    · simp [hx]
  rw [he,memLp_indicator_iff_restrict ho.measurableSet]
  have hf : Continuous f :=
    ((hη.pow 2).mul (halfWeight_continuous hφ)).smul hψ
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  exact ((hf.norm.pow 2).continuousOn.integrableOn_compact hc).mono_set subset_closure

theorem boundary_error_on {U : Set X} (hu : MeasurableSet U) (hs : U ⊆ Ω)
    (he : ∀ x ∈ U, 1/20 ≤ η x) {f ψ F : X → ℂ} {C : ℝ}
    (h : WeightedBound μ (f - Ω.indicator ψ) (boundaryWeight φ η) C)
    (hf : F =ᵐ[μ.restrict U] f)
    (hi : IntegrableOn (fun x => ‖F x - ψ x‖^2 * exp (-φ x)) U μ) :
    (∫ x in U, ‖F x - ψ x‖^2 * exp (-φ x) ∂μ) ≤ 20^4 * C := by
  let G := fun x => ‖(f - Ω.indicator ψ) x‖^2 * exp (-boundaryWeight φ η x)
  have hh : Integrable G μ := h.1
  have hn : ∀ x, 0 ≤ G x := fun x => by unfold G; positivity
  have hm : (∫ x in U, G x ∂μ) ≤ C :=
    (setIntegral_le_integral hh (Eventually.of_forall hn)).trans h.2
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 20^4))
  rw [← integral_const_mul]
  refine integral_mono_ae hi (hh.integrableOn.const_mul _) ?_
  filter_upwards [ae_restrict_mem hu,hf] with x hx hfx
  have hp : 0 < η x := lt_of_lt_of_le (by norm_num) (he x hx)
  change ‖F x - ψ x‖^2 * exp (-φ x) ≤ 20^4 * G x
  unfold G
  rw [Pi.sub_apply,Set.indicator_of_mem (hs hx),hfx,boundary_exp φ hp]
  have h₁ : 1 ≤ (20:ℝ)^4 * η x ^ 4 := by
    rw [← mul_pow]
    exact one_le_pow₀ (by linarith only [he x hx])
  exact (le_mul_of_one_le_left (by positivity) h₁).trans_eq (by ring)

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
