import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff dimension from a sequence of finite covers

At level j the cost of a cover by balls of radius twice the dyadic
scale is bounded by a geometric sequence in every dimension above m.
A point is required to be covered at arbitrarily large levels, which
allows the levels to vary with the point.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] {m : ℕ} {C : ℝ}

private theorem dyadic_cost {d : ℝ} (hd : (m:ℝ) < d) (hC : 0 ≤ C)
    {N k j : ℕ} (hj : j ≤ k) (hc : (N:ℝ)*((1/2:ℝ)^k)^m ≤ C) :
    (N:ℝ≥0∞) * ENNReal.ofReal (4*(1/2:ℝ)^k)^d ≤
      ENNReal.ofReal (C*(4:ℝ)^d) * ENNReal.ofReal ((1/2:ℝ)^(d-m))^j := by
  have he : ((1/2:ℝ)^k)^d =
      ((1/2:ℝ)^k)^m * ((1/2:ℝ)^(d-m))^k := by
    have hp : ((1/2:ℝ)^k)^(d-m) = ((1/2:ℝ)^(d-m))^k := by
      rw [← Real.rpow_natCast_mul (by norm_num),mul_comm (k:ℝ),
        Real.rpow_mul_natCast (by norm_num)]
    rw [← hp,← Real.rpow_natCast ((1/2:ℝ)^k) m,
      ← Real.rpow_add (by positivity : 0 < (1/2:ℝ)^k),add_sub_cancel]
  have ht : (1/2:ℝ)^(d-m) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hd)
  rw [ENNReal.ofReal_rpow_of_pos (by positivity),← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.mul_rpow (by norm_num) (by positivity),he]
  calc
    _ = ((N:ℝ)*((1/2:ℝ)^k)^m) * (4:ℝ)^d * ((1/2:ℝ)^(d-m))^k := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity))
      (pow_le_pow_of_le_one (by positivity) ht.le hj) (by positivity) (by positivity)

/-- A limsup of sets admitting at most C times 2^(m j) balls of radius
twice the j-th dyadic scale has Hausdorff dimension at most m. -/
theorem dimH_le_of_dyadic_covers {A : Set Y} (S : ℕ → Finset Y) (hC : 0 ≤ C)
    (hcard : ∀ k, ((S k).card:ℝ)*((1/2:ℝ)^k)^m ≤ C)
    (hcover : ∀ x ∈ A, ∀ i : ℕ, ∃ k ≥ i, ∃ z ∈ S k, dist x z ≤ 2*(1/2:ℝ)^k) :
    dimH A ≤ (m:ℝ≥0∞) := by
  borelize Y
  apply dimH_le
  intro d htop
  by_contra! hlt
  rw [← ENNReal.coe_natCast,ENNReal.coe_lt_coe,← NNReal.coe_lt_coe,NNReal.coe_natCast] at hlt
  let D (k : ℕ) := ENNReal.ofReal (4*(1/2:ℝ)^k)
  let B (k : ℕ) (z : S k) := closedBall z.val (2*(1/2:ℝ)^k)
  have hD : Tendsto D atTop (𝓝 0) := by
    simpa [D] using ENNReal.tendsto_ofReal
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul 4)
  have hsize (k : ℕ) (z : S k) : ediam (B k z) ≤ D k := by
    apply ediam_le_of_forall_dist_le
    intro u hu v hv
    linarith only [dist_triangle_right u v z.val,mem_closedBall.mp hu,mem_closedBall.mp hv]
  let T (i : ℕ) (w : Σ j : ℕ, ↥(S (i+j))) := B (i+w.1) w.2
  have hmesh (i : ℕ) (w : Σ j : ℕ, ↥(S (i+j))) : ediam (T i w) ≤ D i := by
    refine (hsize _ _).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)
  have hcov (i : ℕ) : A ⊆ ⋃ w, T i w := by
    intro x hx
    obtain ⟨k,hk,z,hz,hxz⟩ := hcover x hx i
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    exact mem_iUnion.mpr ⟨⟨j,⟨z,hz⟩⟩,mem_closedBall.mpr hxz⟩
  let q := ENNReal.ofReal ((1/2:ℝ)^((d:ℝ)-m))
  have hq : q < 1 := ENNReal.ofReal_lt_one.mpr
    (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hlt))
  let M := ENNReal.ofReal (C*(4:ℝ)^(d:ℝ))
  have hfin : M*(1-q)⁻¹ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hq).ne')
  apply hfin
  apply top_unique
  rw [← htop]
  refine (hausdorffMeasure_le_liminf_tsum _ _ D hD T (Eventually.of_forall hmesh)
    (Eventually.of_forall hcov)).trans (liminf_le_of_frequently_le
      (Eventually.frequently (Eventually.of_forall fun i => ?_)))
  rw [ENNReal.tsum_sigma',← ENNReal.tsum_geometric,← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro j
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _z : S (i+j), D (i+j) ^ (d:ℝ) := Finset.sum_le_sum fun z _ =>
      ENNReal.rpow_le_rpow (hsize (i+j) z) d.coe_nonneg
    _ = ((S (i+j)).card : ℝ≥0∞) * D (i+j) ^ (d:ℝ) := by simp
    _ ≤ _ := dyadic_cost hlt hC (Nat.le_add_left j i) (hcard (i+j))

end CheegerColding
