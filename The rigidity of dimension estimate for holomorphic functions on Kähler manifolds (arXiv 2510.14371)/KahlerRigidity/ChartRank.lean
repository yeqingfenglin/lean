import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The differential on the maximal-rank set

A generalized inverse of the differential gives coordinates in which
projection of the chart is linear. Rank-nullity then identifies its
kernel with the kernel of the chart differential throughout a neighborhood.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000

open Set Filter Module Metric
open scoped Topology ContDiff

namespace KahlerRigidity.ChartDimension

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
theorem generalized_inverse (A : E →L[ℝ] F) :
    ∃ B : F →L[ℝ] E, ∀ x, A (B (A x)) = A x := by
  let L := A.toLinearMap
  obtain ⟨J,hJ⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨B,hB⟩ := J.exists_extend
  refine ⟨B.toContinuousLinearMap,fun x => ?_⟩
  have h : L.rangeRestrict (B (L x)) = L.rangeRestrict x := by
    change L.rangeRestrict ((B.comp L.range.subtype) (L.rangeRestrict x)) = _
    rw [hB,← LinearMap.comp_apply,hJ,LinearMap.id_apply]
  exact congrArg Subtype.val h

def rank (A : E →L[ℝ] F) := finrank ℝ A.toLinearMap.range

omit [FiniteDimensional ℝ E] in
theorem rank_comp_le (A : E →L[ℝ] F) (B : E →L[ℝ] E) :
    rank (A.comp B) ≤ rank A :=
  Submodule.finrank_mono (LinearMap.range_comp_le_range B.toLinearMap A.toLinearMap)

omit [FiniteDimensional ℝ F] in
theorem same_kernel {A L : E →L[ℝ] F} (hl : rank L ≤ rank A) {P : F →L[ℝ] F}
    (he : P.comp L = A) {v : E} (hv : A v = 0) : L v = 0 := by
  have hsub : L.toLinearMap.ker ≤ A.toLinearMap.ker := by
    intro x hx
    change L x = 0 at hx
    change A x = 0
    rw [← he,ContinuousLinearMap.comp_apply,hx,map_zero]
  have hd : finrank ℝ A.toLinearMap.ker ≤ finrank ℝ L.toLinearMap.ker := by
    have h₁ := A.toLinearMap.finrank_range_add_finrank_ker
    have h₂ := L.toLinearMap.finrank_range_add_finrank_ker
    unfold rank at hl
    omega
  have h := Submodule.eq_of_le_of_finrank_le hsub hd
  exact (show v ∈ L.toLinearMap.ker by rw [h]; exact hv)

omit [FiniteDimensional ℝ F] in
theorem maximal_rank (e : OpenPartialHomeomorph E F) {x : E}
    (hx : x ∈ e.source) (hd : ContDiffAt ℝ 1 e x) :
    ∃ a ∈ e.source, ContDiffAt ℝ 1 e a ∧
      ∀ᶠ y in 𝓝 a, ContDiffAt ℝ 1 e y ∧ rank (fderiv ℝ e y) ≤ rank (fderiv ℝ e a) := by
  let S := {y | y ∈ e.source ∧ ContDiffAt ℝ 1 e y}
  let R := fun y => rank (fderiv ℝ e y)
  have hb : BddAbove (R '' S) := by
    refine ⟨finrank ℝ E,?_⟩
    rintro _ ⟨y,_,rfl⟩
    exact (fderiv ℝ e y).toLinearMap.finrank_range_le
  obtain ⟨a,⟨ha,had⟩,h⟩ := Nat.sSup_mem (show (R '' S).Nonempty from
    ⟨_,mem_image_of_mem R (show x ∈ S from ⟨hx,hd⟩)⟩) hb
  refine ⟨a,ha,had,?_⟩
  filter_upwards [e.open_source.mem_nhds ha,had.eventually (by simp)] with y hy hyd
  exact ⟨hyd,(le_csSup hb (mem_image_of_mem R (show y ∈ S from ⟨hy,hyd⟩))).trans_eq h.symm⟩

end KahlerRigidity.ChartDimension
