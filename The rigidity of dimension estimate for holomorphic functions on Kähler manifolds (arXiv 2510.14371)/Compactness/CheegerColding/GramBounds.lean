import CheegerColding.GramWeights

/-!
# Uniform bounds for the polynomial weights on a bounded set of matrices
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

open scoped ContDiff

variable {j : ℕ} {L : ℝ}

def gramUnit (j : ℕ) : GramArray j := fun i l => if i = l then 1 else 0

theorem gramWeight_unit (j : ℕ) : gramWeight (gramUnit j) = 1 := by
  have h : Matrix.of (gramUnit j) = (1 : Matrix (Fin j) (Fin j) ℝ) := by
    ext i l
    rw [Matrix.one_apply]
    rfl
  rw [gramWeight,h,Matrix.det_one,one_pow]

theorem gramWeight_lower (j : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ G : GramArray j, ‖G - gramUnit j‖ < δ → 1/2 ≤ gramWeight G := by
  have hp : 1/2 < gramWeight (gramUnit j) := by rw [gramWeight_unit]; norm_num
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp
    ((gramWeight_smooth j).continuous.continuousAt.preimage_mem_nhds (lt_mem_nhds hp))
  exact ⟨δ,hδ,fun G h => (mem_Ioi.mp (hs (mem_ball.mpr (by rwa [dist_eq_norm])))).le⟩

structure GramBounds (j : ℕ) (L C : ℝ) : Prop where
  pos : 0 < C
  weight : ∀ G : GramArray j, ‖G‖ ≤ L^2 → gramWeight G ≤ C
  coeff : ∀ G : GramArray j, ‖G‖ ≤ L^2 → ∀ v : Fin j → ℝ, ‖v‖ ≤ 1 → ∀ i : Fin j,
    |gramCoefficient i (G,v)| ≤ C
  deriv : ∀ G : GramArray j, ‖G‖ ≤ L^2 → ∀ v : Fin j → ℝ, ‖v‖ ≤ 1 → ∀ i : Fin j,
    ‖fderiv ℝ (gramCoefficient i) (G,v)‖ ≤ C

theorem exists_gramBounds (j : ℕ) (L : ℝ) : ∃ C : ℝ, GramBounds j L C := by
  let E := GramArray j × (Fin j → ℝ)
  let f (p : E) (i : Fin j) := |gramCoefficient i p| + ‖fderiv ℝ (gramCoefficient i) p‖
  let F (p : E) := gramWeight p.1 + ∑ i, f p i
  have hc : Continuous F := by
    refine ((gramWeight_smooth j).continuous.comp continuous_fst).add (continuous_finsetSum _ ?_)
    intro i _
    exact (gramCoefficient_smooth i).continuous.abs.add
      ((gramCoefficient_smooth i).continuous_fderiv (by simp)).norm
  have hn (p : E) (i : Fin j) : 0 ≤ f p i := by unfold f; positivity
  obtain ⟨B,hB⟩ := ((isCompact_closedBall (0:GramArray j) (L^2)).prod
    (isCompact_closedBall (0:Fin j → ℝ) 1)).exists_bound_of_continuousOn hc.continuousOn
  let C := |B|+1
  have hb (G : GramArray j) (hg : ‖G‖ ≤ L^2) (v : Fin j → ℝ) (hv : ‖v‖ ≤ 1) :
      gramWeight G + ∑ i, f (G,v) i ≤ C := by
    have h := hB (G,v) ⟨mem_closedBall_zero_iff.mpr hg,mem_closedBall_zero_iff.mpr hv⟩
    rw [Real.norm_eq_abs] at h
    exact ((le_abs_self _).trans h).trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
  have hi (G : GramArray j) (hg : ‖G‖ ≤ L^2) (v : Fin j → ℝ) (hv : ‖v‖ ≤ 1) (i : Fin j) :
      f (G,v) i ≤ C :=
    (Finset.single_le_sum (f := f (G,v)) (fun k _ => hn _ k) (Finset.mem_univ i)).trans
      ((le_add_of_nonneg_left (gramWeight_nonneg G)).trans (hb G hg v hv))
  refine ⟨C,by unfold C; positivity,?_,?_,?_⟩
  · intro G hg
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hn (G,0) i)).trans
      (hb G hg 0 (by simp))
  · exact fun G hg v hv i => (le_add_of_nonneg_right (norm_nonneg _)).trans (hi G hg v hv i)
  · exact fun G hg v hv i => (le_add_of_nonneg_left (abs_nonneg _)).trans (hi G hg v hv i)

end CheegerColding
