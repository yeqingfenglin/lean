import CheegerColding.RichBlowupCover

/-!
# Selecting a ball that cannot be covered at low cost

If every small ball has a finite cover by balls of at most half the radius
and no greater total d-power cost, the covers can be iterated. The resulting
bound on Hausdorff measure contradicts dimension strictly greater than d.
The iteration uses the induced metric on the original subset. No closedness,
measurability or local compactness of this subset is needed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open Measure

namespace RichBlowup

variable {Y : Type*} [MetricSpace Y] {d : ℝ≥0} {R : ℝ}

/-- A finite family of balls of possibly different radii. -/
structure Family (Y : Type*) where
  ι : Type
  [finite : Fintype ι]
  center : ι → Y
  radius : ι → ℝ

attribute [instance] Family.finite

/-- The radius cap controls the mesh. The second bound controls Hausdorff cost. -/
def Covers (x : Y) (r δ : ℝ) (d : ℝ≥0) (B : Family Y) : Prop :=
  (∀ i, 0 < B.radius i ∧ B.radius i ≤ δ) ∧
  (∑ i, (B.radius i)^(d:ℝ)) ≤ r^(d:ℝ) ∧
  ∀ y ∈ closedBall x r, ∃ i, dist y (B.center i) ≤ B.radius i

def Refinable (x : Y) (r : ℝ) (d : ℝ≥0) : Prop :=
  ∃ B : Family Y, Covers x r (r/2) d B

theorem iterate (hR : 0 < R)
    (h : ∀ x : Y, ∀ r : ℝ, 0 < r → r ≤ R → Refinable x r d)
    (x : Y) (k : ℕ) : ∃ B : Family Y, Covers x R (R*(1/2)^k) d B := by
  classical
  induction k with
  | zero =>
    let B : Family Y := { ι := Unit, center := fun _ => x, radius := fun _ => R }
    refine ⟨B,fun i => ⟨hR,by simp [B]⟩,by simp [B],?_⟩
    exact fun y hy => ⟨(),mem_closedBall.mp hy⟩
  | succ k ih =>
    obtain ⟨B,hb,hs,hc⟩ := ih
    have hr : R*(1/2)^k ≤ R :=
      mul_le_of_le_one_right hR.le (pow_le_one₀ (by norm_num) (by norm_num))
    choose C hC using fun i => h (B.center i) (B.radius i) (hb i).1 ((hb i).2.trans hr)
    let D : Family Y := {
      ι := Σ i : B.ι, (C i).ι
      center := fun ij => (C ij.1).center ij.2
      radius := fun ij => (C ij.1).radius ij.2 }
    refine ⟨D,?_,?_,?_⟩
    · rintro ⟨i,j⟩
      refine ⟨((hC i).1 j).1,((hC i).1 j).2.trans ?_⟩
      rw [pow_succ,← mul_assoc,mul_one_div]
      exact div_le_div_of_nonneg_right (hb i).2 (by norm_num)
    · change (∑ ij : Σ i : B.ι, (C i).ι, ((C ij.1).radius ij.2)^(d:ℝ)) ≤ _
      rw [Fintype.sum_sigma]
      exact (Finset.sum_le_sum fun i _ => (hC i).2.1).trans hs
    intro y hy
    obtain ⟨i,hi⟩ := hc y hy
    obtain ⟨j,hj⟩ := (hC i).2.2 y (mem_closedBall.mpr hi)
    exact ⟨⟨i,j⟩,hj⟩

theorem dimension (hR : 0 < R)
    (h : ∀ x : Y, ∀ r : ℝ, 0 < r → r ≤ R → Refinable x r d)
    (x : Y) : dimH (closedBall x R) ≤ (d : ℝ≥0∞) := by
  borelize Y
  choose B hB using iterate hR h x
  let S (k : ℕ) (i : (B k).ι) := closedBall ((B k).center i) ((B k).radius i)
  let D (k : ℕ) := ENNReal.ofReal (2*(R*(1/2)^k))
  have hD : Tendsto D atTop (𝓝 0) := by
    have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)
    simpa [D] using ENNReal.tendsto_ofReal ((h₀.const_mul R).const_mul 2)
  have hd (k : ℕ) (i : (B k).ι) :
      ediam (S k i) ≤ ENNReal.ofReal (2 * (B k).radius i) := by
    apply ediam_le_of_forall_dist_le
    intro u hu v hv
    linarith only [dist_triangle_right u v ((B k).center i),mem_closedBall.mp hu,mem_closedBall.mp hv]
  have hsize (k : ℕ) (i : (B k).ι) : ediam (S k i) ≤ D k :=
    (hd k i).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (((hB k).1 i).2) (by norm_num)))
  have hcover (k : ℕ) : closedBall x R ⊆ ⋃ i, S k i := by
    intro u hu
    obtain ⟨i,hi⟩ := (hB k).2.2 u hu
    exact mem_iUnion.mpr ⟨i,mem_closedBall.mpr hi⟩
  apply dimH_le_of_hausdorffMeasure_ne_top
  apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := (2:ℝ)^(d:ℝ)*R^(d:ℝ)))
  refine (hausdorffMeasure_le_liminf_sum _ _ D hD S (Eventually.of_forall hsize)
    (Eventually.of_forall hcover)).trans (liminf_le_of_frequently_le
      (Eventually.frequently (Eventually.of_forall fun k => ?_)))
  have hp (i : (B k).ι) : 0 < (B k).radius i := ((hB k).1 i).1
  calc
    _ ≤ ∑ i : (B k).ι, ENNReal.ofReal ((2:ℝ)^(d:ℝ) * ((B k).radius i)^(d:ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      have h₂ : 0 < 2 * (B k).radius i := mul_pos (by norm_num) (hp i)
      rw [← Real.mul_rpow (by norm_num) (hp i).le,← ENNReal.ofReal_rpow_of_pos h₂]
      exact ENNReal.rpow_le_rpow (hd k i) d.coe_nonneg
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (by positivity)
          (Real.rpow_nonneg (hp i).le _)),← Finset.mul_sum]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hB k).2.1 (by positivity))

/-- A subset of dimension greater than d contains a ball in the induced metric
that admits no finite refinement of mesh half the radius and cost at most r^d. -/
theorem select_ball [SecondCountableTopology Y] {A : Set Y} (hA : (d:ℝ≥0∞) < dimH A)
    {t : ℝ} (ht : 0 < t) :
    ∃ q : A, ∃ r : Set.Ioi (0:ℝ), r.val < t ∧ ¬ Refinable q r.val d := by
  by_contra hn
  have hs (x : A) (r : ℝ) (hr : 0 < r) (hr' : r ≤ t/2) : Refinable x r d := by
    by_contra h
    exact hn ⟨x,⟨r,hr⟩,hr'.trans_lt (half_lt_self ht),h⟩
  have hdim : (d:ℝ≥0∞) < dimH (univ : Set A) := by
    rw [← isometry_subtype_coe.dimH_image,image_univ,Subtype.range_coe]
    exact hA
  obtain ⟨x,_,hx⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH hdim
  exact (hx _ (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x (half_pos ht)))).not_ge
    (dimension (half_pos ht) hs x)

end RichBlowup

end CheegerColding
