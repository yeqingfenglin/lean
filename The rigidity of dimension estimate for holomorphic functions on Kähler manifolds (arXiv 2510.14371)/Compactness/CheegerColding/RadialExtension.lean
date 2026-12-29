import CheegerColding.LimitContraction

/-!
# Extension past almost every point

For a fixed pole, almost every distinct endpoint lies strictly inside
a minimizing segment from that pole. The argument uses that the radial
distortion tends to one as time tends to one, at fixed radius and fixed
curvature parameter.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [IsFiniteMeasureOnCompacts μ] {n : ℕ} {K : ℝ}

def ExtendibleFrom (p x : Y) : Prop :=
  ∃ b : Y, b ≠ x ∧ dist p x + dist x b = dist p b

omit [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem extendible_of_mem_radialImage {p x : Y} {A : Set Y} {t : ℝ}
    (ht : t < 1) (hx : x ∈ radialImage p t A) (hxp : x ≠ p) : ExtendibleFrom p x := by
  obtain ⟨b,_,hbx,hx⟩ := hx
  refine ⟨b,?_,?_⟩
  · rintro rfl
    have hp := dist_pos.mpr hxp
    exact (mul_lt_of_lt_one_left hp ht).ne hx.symm
  · rw [dist_comm p x,dist_comm x b,dist_comm p b,hbx,hx]
    ring

theorem contractionFactor_tendsto_one (n : ℕ) (K R : ℝ) :
    Tendsto (contractionFactor n K R) (𝓝[<] 1) (𝓝 1) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := ((((ht.const_sub 1).const_mul K).mul_const R).rexp.pow (n-1)).mul
    ((ht.pow n).inv₀ (by simp))
  unfold contractionFactor
  simpa using h

theorem CompactRadialComparison.null_nonextendible (h : CompactRadialComparison n K μ)
    (p : Y) {R : ℝ} (hR : 0 < R) :
    μ {x | x ∈ closedBall p R ∧ x ≠ p ∧ ¬ ExtendibleFrom p x} = 0 := by
  let S := closedBall p R
  let E := {x | x ∈ S ∧ x ≠ p ∧ ¬ ExtendibleFrom p x}
  have hs : IsCompact S := isCompact_closedBall _ _
  have hf : μ S ≠ ⊤ := hs.measure_lt_top.ne
  have hin : E ⊆ S := fun _ hx => hx.1
  have h₁ : μ.real S ≤ μ.real S - μ.real E := by
    have ht := (contractionFactor_tendsto_one n K (R+1+1)).mul_const (μ.real S - μ.real E)
    rw [one_mul] at ht
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds zero_lt_one)] with t ht₁ ht₀
    have ht' : t < 1 := ht₁
    have htp : 0 < t := ht₀
    have hT := compact_radialImage p htp.le hs
    have hsub : radialImage p t S ⊆ S := (radialImage_subset htp.le (Subset.refl
      (closedBall p R))).trans (closedBall_subset_closedBall (mul_le_of_le_one_left hR.le ht'.le))
    have he : E ⊆ S \ radialImage p t S := fun _ hx =>
      ⟨hx.1,fun hx' => hx.2.2 (extendible_of_mem_radialImage ht' hx' hx.2.1)⟩
    have hm := measureReal_mono (μ := μ) he (measure_ne_top_of_subset sdiff_subset hf)
    rw [measureReal_sdiff hsub hT.measurableSet hf] at hm
    exact (h p (show 0 < R+1 by positivity) htp ht'.le hs (closedBall_subset_ball
      (lt_add_one R))).trans (mul_le_mul_of_nonneg_left (by linarith only [hm])
        (contractionFactor_pos _ _ _ htp).le)
  exact (measureReal_eq_zero_iff (measure_ne_top_of_subset hin hf)).mp
    (le_antisymm (by linarith only [h₁]) measureReal_nonneg)

theorem CompactRadialComparison.ae_extendible (h : CompactRadialComparison n K μ) (p : Y) :
    ∀ᵐ x ∂μ, x ≠ p → ExtendibleFrom p x := by
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_iUnion_null fun j : ℕ =>
    h.null_nonextendible p (show 0 < (j:ℝ)+1 by positivity))
  intro x hx
  change ¬ (x ≠ p → ExtendibleFrom p x) at hx
  obtain ⟨hxp,hn⟩ := Classical.not_imp.mp hx
  obtain ⟨j,hj⟩ := exists_nat_gt (dist x p)
  exact mem_iUnion.mpr ⟨j,mem_closedBall.mpr (by linarith),hxp,hn⟩

theorem CompactRadialComparison.ae_extendible_dense (h : CompactRadialComparison n K μ)
    (a : ℕ → Y) : ∀ᵐ x ∂μ, ∀ j, x ≠ a j → ExtendibleFrom (a j) x :=
  ae_all_iff.mpr (fun j => h.ae_extendible (a j))

end CheegerColding
