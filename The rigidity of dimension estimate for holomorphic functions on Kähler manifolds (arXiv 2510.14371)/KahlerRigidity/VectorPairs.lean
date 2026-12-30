import KahlerRigidity.VectorMass
import KahlerRigidity.VectorBochnerGreen
import KahlerRigidity.VectorBochnerProduct
import KahlerRigidity.DomainCauchy
import KahlerRigidity.WeightedCaccioppoliForms
import KahlerRigidity.WeightedCompact

/-!
# Weighted energy and scalar products of tangent fields
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => EuclideanSpace ℝ (Fin m)
local notation "TX" => TangentSpace (𝓡 m)
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
local notation "IT" => ((𝓡 m).prod (𝓡 m))

variable {V W A : ∀ x : X, TangentSpace (𝓡 m) x} {θ : X → ℝ} {x : X}



omit [MeasurableSpace X] [BorelSpace X] in
theorem energy_cauchy (V W : TM) (x : X) :
    energy K V W x ^ 2 ≤ energy K V V x * energy K W W x := by
  let _ : Bundle.RiemannianBundle (TX : X → Type _) := ⟨g.toRiemannianMetric⟩
  let u := fun i => dbar K V x (g.orthonormalBasis x i)
  let v := fun i => dbar K W x (g.orthonormalBasis x i)
  have he : |∑ i, ⟪u i,v i⟫_ℝ| ≤ ∑ i, ‖u i‖ * ‖v i‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => abs_real_inner_le_norm _ _)
  change (∑ i, ⟪u i,v i⟫_ℝ)^2 ≤ (∑ i, ⟪u i,u i⟫_ℝ) * ∑ i, ⟪v i,v i⟫_ℝ
  simp only [real_inner_self_eq_norm_sq]
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) he 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖))

def massPair (g : RiemannianMetric m X) (θ : X → ℝ) (V W : TM) : ℝ :=
  ∫ x, g.inner x (V x) (W x) * Real.exp (-θ x) ∂g.volumeMeasure

def dirPair (θ : X → ℝ) (V W : TM) : ℝ :=
  ∫ x, energy K V W x * Real.exp (-θ x) ∂g.volumeMeasure

theorem massPair_nonneg (g : RiemannianMetric m X) (θ : X → ℝ) (V : TM) :
    0 ≤ massPair g θ V V :=
  integral_nonneg fun x => mul_nonneg (UniformWeight.inner_nonneg g x _) (Real.exp_pos _).le

theorem dirPair_nonneg (θ : X → ℝ) (V : TM) : 0 ≤ dirPair K θ V V :=
  integral_nonneg fun x => mul_nonneg (energy_nonneg K V x) (Real.exp_pos _).le

theorem dirPair_cauchy (hθ : ContMDiff Iᵣ R ∞ θ)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (cV : HasCompactSupport V)
    (hW : ContMDiff Iᵣ IT ∞ (T% W)) (cW : HasCompactSupport W) :
    dirPair K θ V W ^ 2 ≤ dirPair K θ V V * dirPair K θ W W := by
  refine UniformWeight.cost_cauchy (integrable_energy K hθ hV hV cV)
    (integrable_energy K hθ hW hW cW) (integrable_energy K hθ hV hW cW)
    (fun x => mul_nonneg (energy_nonneg K V x) (Real.exp_pos _).le)
    (fun x => mul_nonneg (energy_nonneg K W x) (Real.exp_pos _).le) ?_
  intro x
  rw [mul_pow,mul_mul_mul_comm (energy K V V x),← pow_two]
  exact mul_le_mul_of_nonneg_right (energy_cauchy K V W x) (sq_nonneg _)

variable (B : MeasurableFrame g)

theorem weighted_integrable (hV : MemLp (B.weighted θ V) 2 g.volumeMeasure)
    (hW : MemLp (B.weighted θ W) 2 g.volumeMeasure) :
    Integrable (fun x => g.inner x (V x) (W x) * Real.exp (-θ x)) g.volumeMeasure := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hV.toLp _) (hW.toLp _)).congr
  filter_upwards [hV.coeFn_toLp,hW.coeFn_toLp] with x hx hy
  rw [hx,hy,B.inner_weighted]

theorem massPair_cauchy (hV : MemLp (B.weighted θ V) 2 g.volumeMeasure)
    (hW : MemLp (B.weighted θ W) 2 g.volumeMeasure) :
    massPair g θ V W ^ 2 ≤ massPair g θ V V * massPair g θ W W := by
  refine UniformWeight.cost_cauchy (weighted_integrable B hV hV)
    (weighted_integrable B hW hW) (weighted_integrable B hV hW)
    (fun x => mul_nonneg (UniformWeight.inner_nonneg g x _) (Real.exp_pos _).le)
    (fun x => mul_nonneg (UniformWeight.inner_nonneg g x _) (Real.exp_pos _).le) ?_
  intro x
  rw [mul_pow,mul_mul_mul_comm (g.inner x (V x) (V x)),← pow_two]
  exact mul_le_mul_of_nonneg_right (UniformWeight.metric_cauchy g x _ _) (sq_nonneg _)

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
