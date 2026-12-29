import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Regular

/-!
# From small-ball estimates to estimates for images

The bound on a ball only has to hold for its intersection with the
domain. No measurability of the image is required.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {S : Set X} {f : X → Y} {c : ℝ≥0∞}

theorem image_measure_le_of_ball [μ.Regular] [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    (hc : c ≠ 0) (hc' : c ≠ ∞)
    (hnull : ∀ A ⊆ S, μ A = 0 → ν (f '' A) = 0)
    (h : ∀ᵐ x ∂μ, x ∈ S → ∀ᶠ r in 𝓝[>] (0:ℝ),
      ν (f '' (S ∩ closedBall x r)) ≤ c * μ (closedBall x r)) :
    ν (f '' S) ≤ c * μ S := by
  rw [S.measure_eq_iInf_isOpen μ]
  simp only [ENNReal.mul_iInf_of_ne hc hc',le_iInf_iff]
  intro U hSU hU
  let G := {x ∈ S | ∀ᶠ r in 𝓝[>] (0:ℝ), ν (f '' (S ∩ closedBall x r)) ≤
    c * μ (closedBall x r)}
  have hbad : μ (S \ G) = 0 := by
    apply measure_mono_null _ (ae_iff.mp h)
    exact fun _ hx ht => hx.2 ⟨hx.1,ht hx.1⟩
  let v := IsUnifLocDoublingMeasure.vitaliFamily μ 1
  let F := fun _ : X => {A : Set X | A ⊆ U ∧ ν (f '' (S ∩ A)) ≤ c * μ A}
  have hv : v.FineSubfamilyOn F G := by
    intro x hx ε hε
    obtain ⟨δ,hδ,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds (hSU hx.1))
    obtain ⟨r,hr,he,hh⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
      ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (lt_min hδ hε))).and hx.2)).exists
    have hl := lt_min_iff.mp he
    refine ⟨closedBall x r,⟨?_,(closedBall_subset_closedBall hl.1.le).trans hsub,hh⟩,
      closedBall_subset_closedBall hl.2.le⟩
    exact IsUnifLocDoublingMeasure.closedBall_mem_vitaliFamily_of_dist_le_mul μ (x := x) (y := x) (K := 1)
      (by rw [dist_self,one_mul]; exact hr.le) hr
  let A := ⋃ p ∈ hv.index, hv.covering p
  have hz : μ (S \ A) = 0 := by
    apply measure_mono_null _ (measure_union_null hbad hv.measure_sdiff_biUnion)
    intro x hx
    exact (em (x ∈ G)).elim (fun hg => Or.inr ⟨hg,hx.2⟩) (fun hg => Or.inl ⟨hx.1,hg⟩)
  have hsub : f '' S ⊆ (f '' (S \ A)) ∪ ⋃ p ∈ hv.index, f '' (S ∩ hv.covering p) := by
    rintro _ ⟨x,hx,rfl⟩
    by_cases hx' : x ∈ A
    · obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp hx'
      exact Or.inr (mem_biUnion hp ⟨x,⟨hx,hxp⟩,rfl⟩)
    · exact Or.inl ⟨x,⟨hx,hx'⟩,rfl⟩
  apply (measure_mono hsub).trans
  apply (measure_union_le _ _).trans
  rw [hnull _ sdiff_subset hz,zero_add]
  apply (measure_biUnion_le ν hv.index_countable _).trans
  calc
    _ ≤ ∑' p : hv.index, c * μ (hv.covering p) :=
      ENNReal.tsum_le_tsum fun p => (hv.covering_mem p.property).2
    _ = c * μ A := by
      rw [ENNReal.tsum_mul_left,show μ A = _ from
        measure_biUnion hv.index_countable hv.covering_disjoint fun _ hp => hv.measurableSet_u hp]
    _ ≤ c * μ U := mul_le_mul_right (measure_mono (iUnion₂_subset fun _ hp =>
      (hv.covering_mem hp).1)) _

end CheegerColding
