import KahlerRigidity.ProperWeightStrict
import KahlerRigidity.UniformWeightGrowth
import KahlerRigidity.LiuApplications

/-!
# Strict weights from proper polynomial-growth families

Use the logarithm of one plus the squared norm of the whole family.
No rank condition on its differential is needed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Set PoincareMT Metric
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

open UniformWeight

variable {m n d k : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X} {F : X → Fin k → ℂ}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ,ℝ)

theorem weight_sublevel_compact (hF : HolomorphicTuple K F) (hpr : IsProperMap F) (t : ℝ) :
    IsCompact {x | UniformWeight.weight F 1 x ≤ t} := by
  refine (hpr.isCompact_preimage (isCompact_closedBall 0 (Real.exp t))).of_isClosed_subset
    (isClosed_le (UniformWeight.weight_smooth K hF one_pos).continuous continuous_const) ?_
  intro x hx
  have h : 1 + squareSum (F x) ≤ Real.exp t :=
    (Real.log_le_iff_le_exp (add_pos_of_pos_of_nonneg one_pos (squareSum_nonneg _))).mp hx
  rw [mem_preimage,mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
  intro i
  have hi : ‖F x i‖^2 ≤ squareSum (F x) := Finset.single_le_sum
    (f := fun j => ‖F x j‖^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [sq_nonneg (‖F x i‖-1)]

variable [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

theorem strict_weight_of_proper (ha : K.AtlasCompatible n)
    (hf : ∀ j, (fun x => F x j) ∈ O n p d) (hpr : IsProperMap F)
    {W : X → ℝ} (hw : ContMDiff Iᵣ R ∞ W)
    (hp : ∀ x v, v ≠ 0 → 0 < K.planeTrace W x v) :
    ∃ (Φ : X → ℝ) (A : ℝ), ContMDiff Iᵣ R ∞ Φ ∧
      (∀ x, Φ x ≤ A + (((2*d):ℕ):ℝ) * Real.log (1 + dist p x)) ∧
      ∀ x v, v ≠ 0 → 0 < K.planeTrace Φ x v := by
  have hF : HolomorphicTuple K F := fun j => K.smooth_and_linear ha (hf j).1
  have hn (x : X) : 0 ≤ UniformWeight.weight F 1 x :=
    Real.log_nonneg (le_add_of_nonneg_right (squareSum_nonneg _))
  obtain ⟨Φ,hΦ,hb,ht⟩ := Richberg.AffineBand.strictify K (UniformWeight.weight_smooth K hF one_pos)
    hn (K.weight_sublevel_compact hF hpr) (weight_psh K hF one_pos) hw hp
  obtain ⟨M,hM,hg⟩ := squareSum_growth (F := F)
    (fun j => (mem_growthSpace.mp (hf j)).2) 0
  refine ⟨Φ,Real.log M + 2,hΦ,fun x => ?_,ht⟩
  have h := hg x
  simp only [shift,sub_zero] at h
  have hdist : 0 < 1 + dist p x := by positivity
  have hh := Real.log_le_log (add_pos_of_pos_of_nonneg one_pos (squareSum_nonneg _)) h
  rw [Real.log_mul hM.ne' (pow_pos hdist _).ne',Real.log_pow] at hh
  change UniformWeight.weight F 1 x ≤ Real.log M + (((2*d):ℕ):ℝ) * Real.log (1 + dist p x) at hh
  linarith only [(hb x).2,hh]

end KahlerRigidity.Liu.ParallelComplexStructure
