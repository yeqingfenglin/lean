import CheegerColding.ChartTaylor

/-!
# Continuous coordinates on a space with additive distance errors

The infimum formula extends real coordinates on an arbitrary list
of marked pairs. A one-sided distance error suffices. The resulting
coordinates are continuous even for a discontinuous choice of marks.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {X : Type*} [MetricSpace X] {ι : Type*} [Nonempty ι] {z : ι → X}
  {f : ι → ℝ} {ε : ℝ}

theorem continuous_extension_error (h : ∀ i j, f i - f j ≤ dist (z i) (z j) + ε) :
    ∃ F : X → ℝ, LipschitzWith 1 F ∧ ∀ i, |F (z i) - f i| ≤ ε := by
  let F (x : X) := ⨅ i, f i + dist x (z i)
  have hb (x : X) : BddBelow (range (fun i => f i + dist x (z i))) := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨f i - dist (z i) x - ε,?_⟩
    rintro _ ⟨j,rfl⟩
    linarith only [h i j,dist_triangle (z i) x (z j)]
  have hle (x : X) (i : ι) : F x ≤ f i + dist x (z i) := ciInf_le (hb _) i
  have hl (x y : X) : F x - F y ≤ dist x y := by
    rw [sub_le_comm]
    apply le_ciInf
    intro i
    linarith only [hle x i,dist_triangle x y (z i)]
  refine ⟨F,LipschitzWith.of_dist_le_mul fun x y => ?_,fun i => ?_⟩
  · rw [Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
    exact ⟨by linarith only [hl y x,dist_comm y x],hl x y⟩
  · have h₁ : f i - ε ≤ F (z i) := by
      apply le_ciInf
      intro j
      linarith only [h i j]
    exact abs_le.mpr ⟨by linarith only [h₁],
      by linarith only [h i i,hle (z i) i,dist_self (z i)]⟩

theorem continuous_euclidean_error {m : ℕ} {g : ι → EuclideanSpace ℝ (Fin (m+1))}
    (hε : 0 ≤ ε) (h : ∀ i j, dist (g i) (g j) ≤ dist (z i) (z j) + ε) :
    ∃ F : X → EuclideanSpace ℝ (Fin (m+1)), Continuous F ∧
      ∀ i, dist (F (z i)) (g i) ≤ ((m+1:ℕ):ℝ)*ε := by
  have hi (a : Fin (m+1)) (i j : ι) : g i a - g j a ≤ dist (z i) (z j) + ε := by
    apply le_trans (le_abs_self _)
    rw [← Real.dist_eq]
    exact (PiLp.dist_apply_le (g i) (g j) a).trans (h i j)
  choose f hf he using fun a => continuous_extension_error (z := z)
    (f := fun i => g i a) (hi a)
  refine ⟨frameMap f,?_,fun i => ?_⟩
  · exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m+1) => ℝ)).symm.continuous.comp
      (continuous_pi (fun a => (hf a).continuous))
  · rw [dist_eq_norm]
    exact norm_le_components hε fun a => he a i

end CheegerColding