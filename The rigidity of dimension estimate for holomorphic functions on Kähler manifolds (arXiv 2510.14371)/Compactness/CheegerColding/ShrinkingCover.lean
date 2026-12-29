import CheegerColding.LargeDensity

/-!
# Hausdorff dimension from a fixed shrinking factor

A local bound by N subballs of relative radius t gives finite
d-dimensional measure on each small ball as soon as N t^d ≤ 1.
All centers stay in the original metric space, which may itself be
a subset with the induced metric.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open MeasureTheory.Measure

variable {Y : Type*} [MetricSpace Y] {R t : ℝ} {N : ℕ} {d : ℝ≥0}

def ShrinkingCover (Y : Type*) [MetricSpace Y] (N : ℕ) (t R : ℝ) : Prop :=
  ∀ x : Y, ∀ r : ℝ, 0 < r → r ≤ R → ∃ S : Finset Y, S.card ≤ N ∧
    ∀ y ∈ closedBall x r, ∃ z ∈ S, dist y z ≤ t * r

theorem ShrinkingCover.iterate (h : ShrinkingCover Y N t R)
    (hR : 0 < R) (ht : t ∈ Ioo (0:ℝ) 1) (x : Y) (j : ℕ) :
    ∃ S : Finset Y, S.card ≤ N^j ∧ ∀ y ∈ closedBall x R, ∃ z ∈ S, dist y z ≤ R*t^j := by
  classical
  induction j with
  | zero => exact ⟨{x},by simp,fun y hy => ⟨x,by simp,by simpa using mem_closedBall.mp hy⟩⟩
  | succ j ih =>
    obtain ⟨S,hS,hc⟩ := ih
    choose V hv hV using fun y : Y => h y (R*t^j) (mul_pos hR (pow_pos ht.1 _))
      (mul_le_of_le_one_right hR.le (pow_le_one₀ ht.1.le ht.2.le))
    refine ⟨S.biUnion V,?_,?_⟩
    · rw [pow_succ]
      exact (Finset.card_biUnion_le_card_mul _ _ N (fun y _ => hv y)).trans
        (Nat.mul_le_mul_right N hS)
    intro y hy
    obtain ⟨u,hu,hyu⟩ := hc y hy
    obtain ⟨z,hz,hd⟩ := hV u y (mem_closedBall.mpr hyu)
    exact ⟨z,Finset.mem_biUnion.mpr ⟨u,hu,hz⟩,by rw [pow_succ',mul_left_comm]; exact hd⟩

theorem shrinking_cost (hR : 0 < R) (ht : 0 < t)
    (hd : (N:ℝ) * t^(d:ℝ) ≤ 1) (j : ℕ) :
    (N:ℝ≥0∞)^j * ENNReal.ofReal (2*(R*t^j)) ^ (d:ℝ) ≤ ENNReal.ofReal ((2*R) ^ (d:ℝ)) := by
  rw [ENNReal.ofReal_rpow_of_pos (by positivity),← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_pow (Nat.cast_nonneg _),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc 2,Real.mul_rpow (by positivity) (pow_nonneg ht.le _),
    ← Real.rpow_natCast_mul ht.le,mul_comm (j:ℝ),Real.rpow_mul_natCast ht.le,
    mul_left_comm,← mul_pow]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hd)

theorem ShrinkingCover.ball_dimension (h : ShrinkingCover Y N t R)
    (hR : 0 < R) (ht : t ∈ Ioo (0:ℝ) 1) (hd : (N:ℝ) * t^(d:ℝ) ≤ 1) (x : Y) :
    dimH (closedBall x R) ≤ (d:ℝ≥0∞) := by
  borelize Y
  choose S hs hcov using h.iterate hR ht x
  let B (j : ℕ) (y : S j) := closedBall y.val (R*t^j)
  let D (j : ℕ) := ENNReal.ofReal (2*(R*t^j))
  have hD : Tendsto D atTop (𝓝 0) := by
    simpa [D] using ENNReal.tendsto_ofReal
      (((tendsto_pow_atTop_nhds_zero_of_lt_one ht.1.le ht.2).const_mul R).const_mul 2)
  have hsize (j : ℕ) (y : S j) : ediam (B j y) ≤ D j := by
    apply ediam_le_of_forall_dist_le
    intro u hu v hv
    linarith only [dist_triangle_right u v y.val,mem_closedBall.mp hu,mem_closedBall.mp hv]
  have hcover (j : ℕ) : closedBall x R ⊆ ⋃ y : S j, B j y := by
    intro u hu
    obtain ⟨y,hy,huy⟩ := hcov j u hu
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,mem_closedBall.mpr huy⟩
  apply dimH_le_of_hausdorffMeasure_ne_top
  apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := (2*R)^(d:ℝ)))
  refine (hausdorffMeasure_le_liminf_sum _ _ D hD B (Eventually.of_forall hsize)
    (Eventually.of_forall hcover)).trans (liminf_le_of_frequently_le
      (Eventually.frequently (Eventually.of_forall fun j => ?_)))
  calc
    _ ≤ ∑ _y : S j, D j ^ (d:ℝ) := Finset.sum_le_sum fun y _ =>
      ENNReal.rpow_le_rpow (hsize j y) d.coe_nonneg
    _ = ((S j).card : ℝ≥0∞) * D j ^ (d:ℝ) := by simp
    _ ≤ (N:ℝ≥0∞)^j * D j ^ (d:ℝ) :=
      mul_le_mul_left (by exact_mod_cast hs j) _
    _ ≤ _ := shrinking_cost hR ht.1 hd j

end CheegerColding