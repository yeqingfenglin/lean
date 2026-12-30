import KahlerRigidity.ChartFibers
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# A smooth chart has the expected dimension

For a local homeomorphism it suffices to assume forward C¹ regularity
at one point. Select a nearby point of locally maximal rank. A first
order correction with derivative the identity gives local coordinates
in which the projection onto the range of the derivative is linear.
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

theorem regular_point (e : OpenPartialHomeomorph E F) {x : E}
    (hx : x ∈ e.source) (hd : ContDiffAt ℝ 1 e x) :
    ∃ a ∈ e.source, Function.Bijective (fderiv ℝ e a) := by
  obtain ⟨a,ha,hd',hr⟩ := maximal_rank e hx hd
  let A := fderiv ℝ e a
  obtain ⟨B,hB⟩ := generalized_inverse A
  let f := fun y => y + (B (e y) - B (A y))
  have hf : ContDiffAt ℝ 1 f a :=
    contDiffAt_id.add ((B.contDiff.contDiffAt.comp a hd').sub (B.comp A).contDiff.contDiffAt)
  have hdA : HasFDerivAt e A a := (hd'.differentiableAt one_ne_zero).hasFDerivAt
  have hid : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) a := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) a).add
      ((B.hasFDerivAt.comp a hdA).sub (B.comp A).hasFDerivAt)
    rw [sub_self,add_zero] at h
    exact h
  let g := hf.toOpenPartialHomeomorph f hid one_ne_zero
  let b := f a
  have hs : a ∈ g.source := hf.mem_toOpenPartialHomeomorph_source hid one_ne_zero
  have ht : b ∈ g.target := g.map_source hs
  have hba : g.symm b = a := g.left_inv hs
  have hcont : Tendsto g.symm (𝓝 b) (𝓝 a) := hba ▸ (g.symm.continuousAt ht).tendsto
  have hdiff : ContDiffAt ℝ 1 g.symm b := hf.to_localInverse hid one_ne_zero
  let c := g.symm.trans e
  have hb : b ∈ c.source := ⟨ht,show g.symm b ∈ e.source by rw [hba]; exact ha⟩
  have he : (A.comp B) ∘ c =ᶠ[𝓝 b] A := by
    filter_upwards [g.open_target.mem_nhds ht] with y hy
    have hy' : f (g.symm y) = y := g.right_inv hy
    change A (B (e (g.symm y))) = A y
    conv_rhs => rw [← hy']
    simp only [f,map_add,map_sub,hB]
    abel
  have hlocal : ∀ᶠ y in 𝓝 b, DifferentiableAt ℝ c y ∧ rank (fderiv ℝ c y) ≤ rank A := by
    filter_upwards [hcont.eventually hr,hdiff.eventually (by simp)] with y hy hg
    have h₁ := hy.1.differentiableAt one_ne_zero
    have h₂ := hg.differentiableAt one_ne_zero
    refine ⟨h₁.comp y h₂,?_⟩
    change rank (fderiv ℝ (e ∘ g.symm) y) ≤ rank A
    rw [fderiv_comp y h₁ h₂]
    exact (rank_comp_le _ _).trans hy.2
  have hi := injective_linear_part hb he hlocal
  have hj := injective_projection hb he hi
  refine ⟨a,ha,hi,fun z => ⟨B z,hj ?_⟩⟩
  exact hB (B z)

theorem dimension_eq (e : OpenPartialHomeomorph E F) {x : E}
    (hx : x ∈ e.source) (hd : ContDiffAt ℝ 1 e x) :
    finrank ℝ E = finrank ℝ F := by
  obtain ⟨a,_,hb⟩ := regular_point e hx hd
  exact (LinearEquiv.ofBijective (fderiv ℝ e a).toLinearMap hb).finrank_eq

end KahlerRigidity.ChartDimension
