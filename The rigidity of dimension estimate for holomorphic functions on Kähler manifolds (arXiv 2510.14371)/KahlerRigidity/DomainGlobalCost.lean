import KahlerRigidity.DomainCost
import KahlerRigidity.WeightedCompact
import KahlerRigidity.WeightedCommutator
import KahlerRigidity.EnvelopeUniform

/-!
# Global weighted approximation with an integrated error

The strict lower bound of order 1/r² is used only where the compact
datum has nonzero gradient.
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


theorem weak_global_cost [PreconnectedSpace X]
    {r : ℝ} (hr : 0 < r)
    (hc : ContMDiff Iᵣ R ∞ c) (cc : HasCompactSupport c)
    (hφ : ContMDiff Iᵣ R ∞ φ) (ht : ∀ x v, v ≠ 0 → 0 < K.planeTrace φ x v)
    (hl : ∀ x, D.gradient c x ≠ 0 → ∀ v, (1/r^2)*g.inner x v v ≤ K.planeTrace φ x v)
    (hric : ∀ x v, 0 ≤ D.ricci x v v) :
    ∃ H, WeakSolution K φ H ∧
      WeightedBound g.volumeMeasure (H - fun x => (c x : ℂ)) φ (2*r^2 * ∫ x,
        g.inner x (D.gradient c x) (D.gradient c x) * Real.exp (-φ x) ∂g.volumeMeasure) := by
  let W := fun x => g.inner x (D.gradient c x) (D.gradient c x) * Real.exp (-φ x)
  let E := fun x => r^2 * W x
  have hg := D.contMDiff_gradient hc
  have hreg : ContMDiff Iᵣ R ∞
      (fun z => g.inner z (D.gradient c z) (D.gradient c z)) := fun z =>
    (inner_reg g (Eventually.of_forall hg) (Eventually.of_forall hg) (x := z)).self_of_nhds
  have hi : Integrable W g.volumeMeasure := by
    apply (hreg.continuous.mul hφ.continuous.neg.rexp).integrable_of_hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact cc.isCompact ?_
    intro z hz
    by_contra hn
    exact hz (by simp [D.gradient_eq_zero_of_notMem_tsupport hn])
  have hE : Integrable E g.volumeMeasure := hi.const_mul _
  have hp (x : X) : 0 ≤ E x :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (inner_nonneg g _ _) (Real.exp_pos _).le)
  have hp₀ (x : X) (v : TangentSpace Iᵣ x) : 0 ≤ K.planeTrace φ x v := by
    by_cases he : v = 0
    · simp [← K.tracePair_self (hφ x),he]
    exact (ht x v he).le
  have hcost (x : X) (v : TangentSpace Iᵣ x) :
      g.inner x (D.gradient c x) v ^ 2 * Real.exp (-φ x) ≤ E x * K.planeTrace φ x v := by
    by_cases hx : D.gradient c x = 0
    · simpa only [hx,map_zero,zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,zero_mul] using mul_nonneg (hp x) (hp₀ x v)
    apply le_trans _ (mul_le_mul_of_nonneg_left (hl x hx v) (hp x))
    apply (mul_le_mul_of_nonneg_right (metric_cauchy g x _ _) (Real.exp_pos _).le).trans_eq
    unfold E W
    field_simp
  have hz : ContMDiff Iᵣ R ∞ (0 : X → ℝ) := contMDiff_const
  have hv : 2*r^2 * (∫ x, W x ∂g.volumeMeasure) =
      2 * ∫ x, E x ∂g.volumeMeasure := by
    unfold E
    rw [integral_const_mul,mul_assoc]
  rw [show 2*r^2 * (∫ x, g.inner x (D.gradient c x) (D.gradient c x) *
      Real.exp (-φ x) ∂g.volumeMeasure) = 2 * ∫ x, E x ∂g.volumeMeasure from hv]
  have hcc : HasCompactSupport (fun z => (c z : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact cc.isCompact fun z hz =>
      subset_tsupport c (fun he => hz (by simp [he]))
  refine weak_weighted_of_pairing K hφ (Complex.continuous_ofReal.comp hc.continuous)
    hcc (mul_nonneg (by norm_num) (integral_nonneg hp)) ?_
  intro a b
  have h₁ (x : X) (v : TangentSpace Iᵣ x) :
      planeEnergy K (0 : X → ℝ) x v = 0 := by
    simp [planeEnergy,mvfderiv_zero]
  have h₂ (x : X) : dbar K c 0 x = D.gradient c x := by
    rw [dbar,gradient_zero_function,map_zero,add_zero]
  have h := pairing_cost K hφ hz a.smooth b.smooth hc hz a.hasCompactSupport
    b.hasCompactSupport hric hE hp
  simp only [h₁,h₂,Pi.zero_apply,add_zero,sub_zero,Complex.ofReal_zero,mul_zero] at h
  exact h (fun x _ v => hp₀ x v) (fun x _ v => hcost x v)

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
