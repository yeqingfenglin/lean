import CheegerColding.SingleRay
import CheegerColding.FamilyTransverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Straightening fibers of submersions of relative dimension one
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology

namespace CheegerColding.Parity

open Module
open scoped ContDiff Manifold

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

theorem complete_row {D : E →L[ℝ] V}
    (hd : finrank ℝ E = finrank ℝ V + 1) (hs : Function.Surjective D) :
    ∃ L : E →L[ℝ] ℝ, Function.Bijective (L.prod D) := by
  have hn : ¬ Function.Injective D := by
    intro hin
    have he := LinearMap.finrank_le_finrank_of_injective (f := D.toLinearMap) hin
    omega
  rw [Function.Injective] at hn
  push Not at hn
  obtain ⟨x,y,hxy,hne⟩ := hn
  obtain ⟨l,hl⟩ := Projective.exists_dual_eq_one ℝ (sub_ne_zero.mpr hne)
  let L := l.toContinuousLinearMap
  have he : L (x-y) = 1 := hl
  have hz : D (x-y) = 0 := by rw [map_sub,hxy,sub_self]
  have hs' : Function.Surjective (L.prod D) := by
    rintro ⟨a,v⟩
    obtain ⟨z,hz'⟩ := hs v
    refine ⟨z + (a - L z) • (x-y),?_⟩
    simp [he,hz,hz']
  refine ⟨L,?_,hs'⟩
  have hdim : finrank ℝ E = finrank ℝ (ℝ × V) := by rw [finrank_prod,finrank_self,hd,add_comm]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (L.prod D).toLinearMap)).mpr hs'

omit [FiniteDimensional ℝ V] in
theorem chart_inverse {a x : X} (hx : x ∈ (chartAt E a).source)
    {F : E → ℝ × V} {D : E →L[ℝ] ℝ × V}
    (hf : HasStrictFDerivAt F D (chartAt E a x)) (hd : Function.Bijective D) :
    ∃ e : OpenPartialHomeomorph X (ℝ × V), x ∈ e.source ∧ ⇑e = F ∘ chartAt E a := by
  let d := (LinearEquiv.ofBijective D.toLinearMap hd).toContinuousLinearEquiv
  have hf' : HasStrictFDerivAt F (d : E →L[ℝ] ℝ × V) (chartAt E a x) := hf
  refine ⟨(chartAt E a).trans (hf'.toOpenPartialHomeomorph F),?_,rfl⟩
  exact ⟨hx,hf'.mem_toOpenPartialHomeomorph_source⟩

variable [IsManifold 𝓘(ℝ,E) ∞ X] {S : Set X} {x : X} {G : X → V}

theorem straight_regular (hd : finrank ℝ E = finrank ℝ V + 1)
    (hG : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ G) (hx : G x = 0)
    (hr : TransverseAt E G x) (hh : ∀ᶠ y in 𝓝 x, y ∈ S ↔ G y = 0) :
    StraightAt V S x univ := by
  obtain ⟨a,ha,hs⟩ := hr.resolve_left (not_ne_iff.mpr hx)
  let c := chartAt E a
  obtain ⟨L,hb⟩ := complete_row hd hs
  have hD := (smooth_in_chart hG (c.map_source ha)).hasStrictFDerivAt (by decide)
  have hf := (L.hasStrictFDerivAt (x := c x)).sub_const (L (c x))
  obtain ⟨e,he,he'⟩ := chart_inverse ha (hf.prodMk hD) hb
  apply straightAt_of_eventually e he
  · rw [he']
    change (L (c x) - L (c x),G (c.symm (c x))) = _
    rw [sub_self,c.left_inv ha,hx]
  · filter_upwards [hh,c.open_source.eventually_mem ha] with y hy hy'
    rw [he']
    change y ∈ S ↔ G (c.symm (c y)) = 0 ∧ _ ∈ univ
    simp only [c.left_inv hy',mem_univ,and_true,hy]

end CheegerColding.Parity