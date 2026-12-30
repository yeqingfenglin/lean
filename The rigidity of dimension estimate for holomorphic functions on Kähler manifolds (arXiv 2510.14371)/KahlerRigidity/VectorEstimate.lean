import KahlerRigidity.VectorSolution
import KahlerRigidity.VectorPairs
import KahlerRigidity.VectorBochner
import PoincareLib.Geometry.Manifold.ContDiff.CompactCutoff

/-!
# Weighted approximation of compact tangent fields

A local lower bound for the Levi form controls the dual pairing against
a field supported in the corresponding ball. The weight need not have
a uniform lower bound on the whole manifold.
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

variable {V W A : (y : X) → TangentSpace (𝓡 m) y} {θ : X → ℝ} {x : X}

/-- Weighted Cauchy–Schwarz, localized to the support of the first field. -/
theorem localized_energy_pairing (hθ : ContMDiff Iᵣ R ∞ θ)
    (hA : ContMDiff Iᵣ IT ∞ (T% A)) (cA : HasCompactSupport A)
    (hW : ContMDiff Iᵣ IT ∞ (T% W)) (cW : HasCompactSupport W)
    {r : ℝ} (hr : 0 < r) {β : X → ℝ} (hβ : Continuous β)
    (hβ₀ : ∀ x, 0 ≤ β x) (hβ₁ : ∀ x ∈ tsupport A, β x = 1/r^2) :
    (∫ x, energy K A W x * Real.exp (-θ x) ∂g.volumeMeasure)^2 ≤
      (r^2 * ∫ x, energy K A A x * Real.exp (-θ x) ∂g.volumeMeasure) *
        ∫ x, β x * energy K W W x * Real.exp (-θ x) ∂g.volumeMeasure := by
  have hG := integrable_weight g hθ (hβ.mul (energy_smooth K hW hW).continuous)
    (energy_support K W hW cW).mul_left
  rw [← integral_const_mul (r^2)]
  refine UniformWeight.cost_cauchy ((integrable_energy K hθ hA hA cA).const_mul (r^2))
    hG (integrable_energy K hθ hA hW cW)
    (fun x => mul_nonneg (sq_nonneg _) (mul_nonneg (energy_nonneg K A x) (Real.exp_pos _).le))
    (fun x => mul_nonneg (mul_nonneg (hβ₀ x) (energy_nonneg K W x)) (Real.exp_pos _).le) ?_
  intro x
  by_cases hx : x ∈ tsupport A
  · rw [hβ₁ x hx,mul_pow]
    refine (mul_le_mul_of_nonneg_right (energy_cauchy K A W x) (sq_nonneg _)).trans_eq ?_
    field_simp
  simp [energy,dbar_zero K hA hx]

variable [ConnectedSpace X] [ProperSpace X]

theorem weak_tangent_estimate (B : MeasurableFrame g) (hb : K.NonnegativeBisectional)
    (q : X) (r : ℝ) (hr : 0 < r) (θ : X → ℝ) (hθ : ContMDiff Iᵣ R ∞ θ)
    (ht : ∀ x v, v ≠ 0 → 0 < K.planeTrace θ x v)
    (hl : ∀ x ∈ ball q r, ∀ v, (1/r^2)*g.inner x v v ≤ K.planeTrace θ x v)
    (A : TM) (hA : ContMDiff Iᵣ IT ∞ (T% A)) (hs : tsupport A ⊆ ball q r) :
    ∃ U : TM, MemLp (B.weighted θ U) 2 g.volumeMeasure ∧ WeakField K θ U ∧
      Integrable (fun x => g.inner x (U x - A x) (U x - A x) * Real.exp (-θ x))
        g.volumeMeasure ∧
      (∫ x, g.inner x (U x - A x) (U x - A x) * Real.exp (-θ x) ∂g.volumeMeasure) ≤
        2*r^2 * ∫ x, energy K A A x * Real.exp (-θ x) ∂g.volumeMeasure := by
  have cA : HasCompactSupport A := (isCompact_closedBall q r).of_isClosed_subset
    (isClosed_tsupport A) (hs.trans ball_subset_closedBall)
  obtain ⟨χ,hχ,_,sχ,hχ₀,hχ₁,_⟩ := Poincare.Manifold.exists_compact_smooth_cutoff
    (I := Iᵣ) cA.isCompact isOpen_ball hs
  let β := fun x => χ x / r^2
  have hβ : Continuous β := hχ.continuous.div_const _
  have hβ₀ (x : X) : 0 ≤ β x := div_nonneg (hχ₀ x).1 (sq_nonneg r)
  have hβ₁ (x : X) (hx : x ∈ tsupport A) : β x = 1/r^2 := by
    unfold β
    rw [(hχ₁.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds]
  have hle (x : X) (v : TX x) : β x * g.inner x v v ≤ K.planeTrace θ x v := by
    by_cases hx : x ∈ ball q r
    · exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (hχ₀ x).2 (sq_nonneg r)) (UniformWeight.inner_nonneg g x v)).trans (hl x hx v)
    have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (sχ h)
    rw [show β x = 0 by simp [β,hz],zero_mul]
    by_cases hv : v = 0
    · simp [hv,planeTrace,D.hessian_eq_inner_connection_gradient (hθ x)]
    exact (ht x v hv).le
  have hn : 0 ≤ ∫ x, energy K A A x * Real.exp (-θ x) ∂g.volumeMeasure :=
    dirPair_nonneg K θ A
  refine field_from_test_estimate K B hθ hA cA (mul_nonneg (by positivity) hn) ?_
  intro W hW cW
  rw [green K hθ hA hW cW]
  have he := localized_energy_pairing K hθ hA cA hW cW hr hβ hβ₀ hβ₁
  have hd := he.trans (mul_le_mul_of_nonneg_left (bochner K hb hθ hW cW hβ hle)
    (mul_nonneg (sq_nonneg _) hn))
  linarith only [hd,sq_nonneg (∫ x, energy K A W x * Real.exp (-θ x) ∂g.volumeMeasure)]

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
