import PDEWeak.RoughModelDeterminant
import PDEWeak.RoughModelLower
import PDEWeak.RoughModelOscillation

/-!
# Applying the rough estimate to data outside every Hölder class

The obstruction persists after changing representatives on a null set,
both for the determinant and for its square root. The estimate is invoked
through the signed measure formulation of Theorem 1.2.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
open Filter Metric Set MeasureTheory TopologicalSpace Laplacian
open scoped Topology ContDiff ENNReal ComplexOrder
open PshLines PshLines.FirstPass.MongeAmpere InteriorCMA InteriorCMA.Density
noncomputable section
namespace PDEWeak.RoughModel
variable {r t ε : ℝ} {z : Space}


theorem root_bounds (hz : z ∈ ball 0 2) : root density z ∈ Icc (1:ℝ) 3 := by
  rw [root_eq]
  exact root_range (radial_nonneg z) (by linarith [radial_lt hz])

theorem root_cont : ContinuousOn (root density) (ball 0 2) := by
  have he : root density = fun z => Real.sqrt (density z) := by
    funext z
    exact root_eq z
  rw [he]
  exact Real.continuous_sqrt.comp_continuousOn density_cont

theorem root_mean : (⨍ z in ball (0:Space) 2, root density z) ≤ 3 := by
  have hi : IntegrableOn (root density) (ball (0:Space) 2) volume := by
    refine Integrable.mono' (integrableOn_const (C := (3:ℝ)) measure_ball_lt_top.ne)
      (root_cont.aestronglyMeasurable measurableSet_ball) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact (Real.norm_of_nonneg (zero_le_one.trans (root_bounds hz).1)).trans_le
      (root_bounds hz).2
  obtain ⟨z,hz,h⟩ := exists_setAverage_le (measure_ball_pos volume (0:Space)
    (by norm_num : (0:ℝ) < 2)).ne' measure_ball_lt_top.ne hi
  exact h.trans (root_bounds hz).2

private theorem no_representative {β : ℝ} (hβ : 0 < β) (hr : 0 < r)
    {F G : Space → ℝ} (hF : ContinuousOn F (ball 0 2))
    (he : G =ᵐ[volume.restrict (ball (0:Space) r)] F)
    (hd : ∀ z ∈ ball 0 2, |density z - density 0| ≤ 4 * |F z - F 0|) :
    holderSeminormOn G (ball (0:Space) r) β = ⊤ := by
  by_contra h
  let C := (holderSeminormOn G (ball (0:Space) r) β).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hb : holderSeminormOn G (ball (0:Space) r) β ≤ ENNReal.ofReal C :=
    (ENNReal.ofReal_toReal h).ge
  have hc := (holderSeminormOn_le_iff_holderOnWith.mp hb).continuousOn
    (Real.toNNReal_pos.mpr hβ)
  have hi : ball (0:Space) (min r 2) ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hj : ball (0:Space) (min r 2) ⊆ ball 0 2 := ball_subset_ball (min_le_right _ _)
  have hGF := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hi he)
    isOpen_ball (hc.mono hi) (hF.mono hj)
  have hp := lt_min hr (by norm_num : (0:ℝ) < 2)
  obtain ⟨z,hz,hz'⟩ := density_oscillation hβ hp (4*C)
  have hz0 := mem_ball_self (x := (0:Space)) hp
  have h₁ := (holderSeminormOn_le_iff hβ.le hC).mp hb _ (hi hz0) z (hi hz)
  rw [hGF hz,hGF hz0,Real.norm_eq_abs] at h₁
  linarith only [h₁,hz',hd z (hj hz)]

theorem density_seminorm_top {β : ℝ} (hβ : 0 < β) (hr : 0 < r)
    {G : Space → ℝ} (he : G =ᵐ[volume.restrict (ball (0:Space) r)] density) :
    holderSeminormOn G (ball (0:Space) r) β = ⊤ :=
  no_representative hβ hr density_cont he (fun z _ => by
    linarith [abs_nonneg (density z - density 0)])

theorem root_seminorm_top {β : ℝ} (hβ : 0 < β) (hr : 0 < r)
    {G : Space → ℝ} (he : G =ᵐ[volume.restrict (ball (0:Space) r)] (root density)) :
    holderSeminormOn G (ball (0:Space) r) β = ⊤ := by
  apply no_representative hβ hr root_cont he
  intro z hz
  have h := root_bounds hz
  have hs : root density z ^ 2 = density z := by
    rw [root_eq]
    exact Real.sq_sqrt (zero_le_one.trans (density_range hz).1)
  have h0 : density 0 = 1 := by simp [density,value,radial]
  have hg0 : root density 0 = 1 := by simp [root,h0]
  rw [h0,hg0,abs_of_nonneg (sub_nonneg.mpr (density_range hz).1),
    abs_of_nonneg (sub_nonneg.mpr h.1)]
  nlinarith [h.1,h.2]

theorem model_c11 :
    ∃ C : ℝ, 0 < C ∧ ContDiffOn ℝ 1 solution (ball 0 1) ∧
      c1HolderNorm solution (ball 0 1) 1 ≤ ENNReal.ofReal C := by
  obtain ⟨hu,M,hM,hs⟩ := solution_initial
  obtain ⟨C,hC,h⟩ := interior_c11_theorem_1_2 (n := 2) (α := 1/2)
    (m := 1) (L := 0) (by decide) (by norm_num) (by norm_num) hM
      (by norm_num) le_rfl 3
  refine ⟨C,hC,h 0 solution density hu solution_psh hs solution_measure
    density_integrable ?_ root_lower root_mean⟩
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz using (root_bounds hz).1

end PDEWeak.RoughModel
