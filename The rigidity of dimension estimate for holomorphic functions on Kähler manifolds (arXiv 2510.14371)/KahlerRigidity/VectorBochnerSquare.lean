import KahlerRigidity.VectorBochnerClosed

/-!
# The nonnegative first derivative term

Pair each contraction with its three rotations. The resulting
four-term sum is the squared norm of the symmetric complex Hessian.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => EuclideanSpace ℝ (Fin m)
local notation "TX" => TangentSpace (𝓡 m)
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
local notation "IT" => ((𝓡 m).prod 𝓘(ℝ, H))

variable {V W A : (y : X) → TangentSpace (𝓡 m) y} {θ : X → ℝ} {x : X}

def cross (V : TM) (x : X) (a b : TX x) :=
  g.inner x (nabla K V x b a) (nabla K V x a b)

theorem cross_symm (V : TM) (x : X) (a b : TX x) :
    cross K V x b a = cross K V x a b := g.symm x _ _

theorem cross_rotate (hV : ContMDiff Iᵣ IT ∞ (T% V)) (x : X) (b : TX x) :
    (∑ i, cross K V x (g.orthonormalBasis x i) b) =
      ∑ i, cross K V x (K.J x (g.orthonormalBasis x i)) b := by
  let N := nablaBilinear K hV x
  let L : TX x →ₗ[ℝ] TX x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a c => g.inner x (N b a) (N c b))
      (by intros; simp [map_add]) (by intros; simp)
      (by intros; simp [map_add]) (by intros; simp)
  exact rotated_trace K x L

theorem cross_four (hV : ContMDiff Iᵣ IT ∞ (T% V)) (x : X) (a b : TX x) :
    0 ≤ cross K V x a b + cross K V x (K.J x a) b +
      cross K V x a (K.J x b) + cross K V x (K.J x a) (K.J x b) := by
  let v := nabla K V x a b + K.J x (nabla K V x (K.J x a) b)
  have h₀ : 0 ≤ g.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    exact (g.pos _ _ hv).le
  apply h₀.trans_eq
  unfold v
  nth_rw 1 [dbar_closed K hV x a b]
  simp only [cross,nabla_anti K hV,map_add,add_apply,map_neg,neg_apply,neg_neg,K.isometry]
  rw [K.skew x (nabla K V x (K.J x b) a),K.skew x (nabla K V x b a)]
  ring

theorem cross_sum_nonnegative (hV : ContMDiff Iᵣ IT ∞ (T% V)) (x : X) :
    0 ≤ ∑ i, ∑ j, cross K V x (g.orthonormalBasis x i) (g.orthonormalBasis x j) := by
  let e := g.orthonormalBasis x
  have hv (a : TX x) : (∑ i, cross K V x a (K.J x (e i))) =
      ∑ i, cross K V x a (e i) := by
    simp_rw [cross_symm K V x _ a]
    exact (cross_rotate K hV x a).symm
  have h := Finset.sum_nonneg (s := Finset.univ) fun i _ =>
    Finset.sum_nonneg (s := Finset.univ) fun j _ => cross_four K hV x (e i) (e j)
  simp only [Finset.sum_add_distrib,hv] at h
  have hrot : (∑ i, ∑ j, cross K V x (K.J x (e i)) (e j)) =
      ∑ i, ∑ j, cross K V x (e i) (e j) := by
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => (cross_rotate K hV x (e j)).symm) ?_
    rw [Finset.sum_comm]
  rw [hrot] at h
  change 0 ≤ ∑ i, ∑ j, cross K V x (e i) (e j)
  linarith only [h]

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
