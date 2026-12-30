import KahlerRigidity.JacobianRank
import KahlerRigidity.JacobianBound

/-!
# Strict plurisubharmonicity away from the critical locus

The squared Jacobian removes all critical points from every positive
superlevel set. Its logarithm contributes the Ricci term, while the
ordinary coordinate weight contributes strict positivity.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle
namespace KahlerRigidity.Liu.ParallelComplexStructure.Jacobian

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 m) y
local notation "IT" => ((𝓡 m).prod (𝓡 m))
local notation "TX" => TangentSpace (𝓡 m)

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
variable {n : ℕ} {x : X} (K : ParallelComplexStructure D)
open scoped Matrix.Norms.Operator Matrix
local notation "E" => (Fin n → ℂ)
local notation "Idx" => (Fin n ⊕ Fin n)
variable {F : X → (Fin n → ℂ)}
open UniformWeight

def density (D : LeviCivitaData g) (F : X → E) (x : X) : ℝ :=
  jacSq D F x * (1 + squareSum (F x))

theorem density_nonneg (D : LeviCivitaData g) (F : X → E) (x : X) :
    0 ≤ density D F x :=
  mul_nonneg (jacSq_nonneg D F x) (add_nonneg zero_le_one (squareSum_nonneg _))

theorem density_pos (D : LeviCivitaData g) (F : X → E) (x : X) :
    0 < density D F x ↔ 0 < jacSq D F x :=
  mul_pos_iff_of_pos_right (add_pos_of_pos_of_nonneg zero_lt_one (squareSum_nonneg _))

theorem density_smooth (hf : HolomorphicTuple K F) : ContMDiff Iᵣ R ∞ (density D F) :=
  (jacSq_smooth K hf).mul (contMDiff_const.add (tuple_smooth K hf))

theorem log_density_smooth (hf : HolomorphicTuple K F) (x : X)
    (h : 0 < density D F x) : ContMDiffAt Iᵣ R ∞ (fun y => Real.log (density D F y)) x :=
  (Real.contDiffAt_log.mpr h.ne').comp_contMDiffAt (density_smooth K hf x)

theorem density_strict (hf : HolomorphicTuple K F) (hdim : m = 2*n)
    (hr : ∀ y v, 0 ≤ D.ricci y v v) (x : X) (h : 0 < density D F x)
    (v : TX x) (hv : v ≠ 0) :
    0 < K.planeTrace (fun y => Real.log (density D F y)) x v := by
  have hj := (density_pos D F x).mp h
  have hnd := (jacSq_pos_iff_rank K hf hdim x).mp hj
  have ht : ∀ᶠ y in 𝓝 x, 0 < jacSq D F y :=
    (jacSq_smooth K hf).continuous.continuousAt.eventually (lt_mem_nhds hj)
  have he : (fun y => Real.log (density D F y)) =ᶠ[𝓝 x]
      fun y => Real.log (jacSq D F y) + UniformWeight.weight F 1 y := by
    filter_upwards [ht] with y hy
    exact Real.log_mul (show 0 < jacSq D F y from hy).ne'
      (add_pos_of_pos_of_nonneg zero_lt_one (squareSum_nonneg _)).ne'
  have hq : SmoothGerm m (fun y => Real.log (jacSq D F y)) x := by
    filter_upwards [ht] with y hy
    exact (Real.contDiffAt_log.mpr (show 0 < jacSq D F y from hy).ne').comp_contMDiffAt
      (jacSq_smooth K hf y)
  rw [K.planeTrace_local he,K.planeTrace_add hq (Eventually.of_forall
    (UniformWeight.weight_smooth K hf zero_lt_one)),jacSq_plane K hf hdim hj]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (hr x v))
    (weight_strict K hf zero_lt_one (hnd v hv))

section Growth

variable {l d : ℕ} {Y : Type*} [MetricSpace Y] [PreconnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin (l+1))) Y] [IsManifold (𝓡 (l+1)) ∞ Y]
  {g' : RiemannianMetric (l+1) Y} {D' : LeviCivitaData g'} (L : ParallelComplexStructure D')
  {p : Y} {G : Y → Fin n → ℂ}

theorem density_growth (hm : 0 < l) (hc : MetricComplete g')
    (hd : ∀ x y, dist x y = (g'.edist x y).toReal) (hr : ∀ z v, 0 ≤ D'.ricci z v v)
    (hf : HolomorphicTuple L G) (he : ∀ j, HasGrowth p d (fun x => G x j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, density D' G x ≤ C * (1 + dist p x)^(4*n*(d-1)+2*d) := by
  obtain ⟨M,hM,hb⟩ := jacSq_growth L hm hc hd hr hf he
  obtain ⟨N,hN,hs⟩ := squareSum_growth he 0
  refine ⟨M*N,mul_pos hM hN,fun x => ?_⟩
  rw [pow_add,mul_mul_mul_comm M]
  have h := hs x
  simp only [shift,sub_zero] at h
  exact mul_le_mul (hb x) h (add_nonneg zero_le_one (squareSum_nonneg _)) (by positivity)

end Growth

end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
