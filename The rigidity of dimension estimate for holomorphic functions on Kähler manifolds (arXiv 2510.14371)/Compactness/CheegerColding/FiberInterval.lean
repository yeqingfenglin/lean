import CheegerColding.ParityCount
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Interval charts on a regular fiber

Straighten the zero set in local product coordinates. At the
distinguished point the additional inequality in the first
coordinate selects a half interval.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology

namespace CheegerColding.Parity

variable {X V : Type*} [TopologicalSpace X] [TopologicalSpace V] [Zero V]
  {S : Set X} {l r : ℝ} (e : OpenPartialHomeomorph X (ℝ × V))

theorem open_fiber_image (hS : ∀ x ∈ S, x ∈ e.source → (e x).2 = 0)
    {I J : Set ℝ} (hJ : IsOpen J) (hI : ∀ x ∈ S, x ∈ e.source → ((e x).1 ∈ J ↔ (e x).1 ∈ I))
    {f : ℝ → S} (hf : ∀ t ∈ I, (t,(0:V)) ∈ e.target ∧ (f t).val = e.symm (t,0)) :
    IsOpen (f '' I) := by
  have he : f '' I = Subtype.val ⁻¹' (e.source ∩ e ⁻¹' (Prod.fst ⁻¹' J)) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨ht',he⟩ := hf _ ht
      have hx : (f t).val ∈ e.source := he.symm ▸ e.map_target ht'
      refine ⟨hx,(hI _ (f t).property hx).mpr ?_⟩
      rw [he,e.right_inv ht']
      exact ht
    · rintro ⟨hx,hx'⟩
      have ht := (hI x.val x.property hx).mp hx'
      refine ⟨_,ht,Subtype.ext ?_⟩
      rw [(hf _ ht).2,← hS _ x.property hx]
      exact e.left_inv hx
  rw [he]
  exact (e.isOpen_inter_preimage (hJ.preimage continuous_fst)).preimage continuous_subtype_val

theorem fiber_interval (hS : ∀ x ∈ S, x ∈ e.source → (e x).2 = 0)
    (hlr : l < r) (h : ∀ t ∈ Icc l r, (t,(0:V)) ∈ e.target ∧ e.symm (t,0) ∈ S) :
    ∃ A : IntervalChart S, A.l = l ∧ A.r = r ∧
      ∀ t ∈ Icc l r, (A.path t).val = e.symm (t,0) := by
  classical
  let f (t : ℝ) : S := if ht : t ∈ Icc l r then ⟨e.symm (t,0),(h t ht).2⟩
    else ⟨e.symm (l,0),(h l (left_mem_Icc.mpr hlr.le)).2⟩
  have hf (t : ℝ) (ht : t ∈ Icc l r) : (f t).val = e.symm (t,0) := by simp only [f,dif_pos ht]
  have hi : InjOn f (Icc l r) := by
    intro s hs t ht hst
    have he := congrArg (fun w : S => e w.val) hst
    change e (f s).val = e (f t).val at he
    rw [hf _ hs,hf _ ht,e.right_inv (h _ hs).1,e.right_inv (h _ ht).1] at he
    exact congrArg Prod.fst he
  have hc : ContinuousOn f (Icc l r) := by
    rw [continuousOn_iff_continuous_domRestrict,Topology.IsInducing.subtypeVal.continuous_iff]
    have hc : ContinuousOn (fun t : ℝ => e.symm (t,0)) (Icc l r) :=
      e.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => (h t ht).1)
    exact hc.domRestrict.congr fun t => (hf _ t.property).symm
  have ho : IsOpen (f '' Ioo l r) := open_fiber_image e hS isOpen_Ioo
    (fun _ _ _ => Iff.rfl) (fun t ht => ⟨(h _ (Ioo_subset_Icc_self ht)).1,
      hf t (Ioo_subset_Icc_self ht)⟩)
  exact ⟨⟨l,r,hlr,f,hi,hc,ho⟩,rfl,rfl,hf⟩

end CheegerColding.Parity