import CheegerColding.FiberInterval
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-!
# A compact regular fiber cannot end at a single point

All assertions are local, so the maps may be specified on an
arbitrary open neighborhood of the compact part under consideration.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology

namespace CheegerColding.Parity

variable {X V : Type*} [TopologicalSpace X] [TopologicalSpace V] [Zero V]
  {S : Set X} {x p : X} {I : Set ℝ}

def StraightAt (V : Type*) [TopologicalSpace V] [Zero V] (S : Set X) (x : X) (I : Set ℝ) : Prop :=
  ∃ e : OpenPartialHomeomorph X (ℝ × V), x ∈ e.source ∧ e x = (0,0) ∧
    ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0 ∧ (e y).1 ∈ I

theorem straightAt_of_eventually (e : OpenPartialHomeomorph X (ℝ × V))
    (hx : x ∈ e.source) (he : e x = (0,0))
    (h : ∀ᶠ y in 𝓝 x, y ∈ S ↔ (e y).2 = 0 ∧ (e y).1 ∈ I) : StraightAt V S x I := by
  obtain ⟨U,hU,ho,hx'⟩ := mem_nhds_iff.mp h
  refine ⟨e.restr U,?_,he,?_⟩
  · rw [e.restr_source' U ho]; exact ⟨hx,hx'⟩
  · rw [e.restr_source' U ho]; exact fun _ hy => hU hy.2

theorem axis_interval (e : OpenPartialHomeomorph X (ℝ × V))
    (hx : x ∈ e.source) (he : e x = (0,0)) :
    ∃ l r : ℝ, 0 ∈ Ioo l r ∧ ∀ t ∈ Icc l r, (t,(0:V)) ∈ e.target := by
  have hc : Continuous (fun t : ℝ => (t,(0:V))) := continuous_id.prodMk continuous_const
  have h : ∀ᶠ t : ℝ in 𝓝 0, (t,(0:V)) ∈ e.target :=
    (hc.tendsto 0).eventually (e.open_target.eventually_mem (by
      rw [← he]; exact e.map_source hx))
  obtain ⟨a,b,hab,hsub⟩ := h.exists_Ioo_subset
  obtain ⟨l,ha,hl⟩ := exists_between hab.1
  obtain ⟨r,hr,hb⟩ := exists_between hab.2
  exact ⟨l,r,⟨hl,hr⟩,fun _ ht => hsub ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩⟩

theorem StraightAt.interior_chart {x : S} (h : StraightAt V S x.val univ) :
    ∃ A : IntervalChart S, x ∈ A.path '' Ioo A.l A.r := by
  obtain ⟨e,hx,he,hS⟩ := h
  obtain ⟨l,r,ht,hI⟩ := axis_interval e hx he
  have hf (t : ℝ) (ht : t ∈ Icc l r) : (t,(0:V)) ∈ e.target ∧ e.symm (t,0) ∈ S := by
    refine ⟨hI _ ht,(hS _ (e.map_target (hI t ht))).mpr ?_⟩
    rw [e.right_inv (hI _ ht)]
    exact ⟨rfl,mem_univ _⟩
  obtain ⟨A,hl,hr,hA⟩ := fiber_interval e
    (fun x hxs hx => ((hS x hx).mp hxs).1) (ht.1.trans ht.2) hf
  refine ⟨A,0,by rw [hl,hr]; exact ht,Subtype.ext ?_⟩
  rw [hA 0 (Ioo_subset_Icc_self ht),← he,e.left_inv hx]

theorem StraightAt.endpoint_chart {x : S} (h : StraightAt V S x.val (Ici 0)) :
    ∃ A : IntervalChart S, A.path A.l = x ∧ IsOpen (A.path '' Ico A.l A.r) := by
  obtain ⟨e,hx,he,hS⟩ := h
  obtain ⟨l,r,ht,hI⟩ := axis_interval e hx he
  have hf (t : ℝ) (ht' : t ∈ Icc 0 r) : (t,(0:V)) ∈ e.target ∧ e.symm (t,0) ∈ S := by
    have hi := hI t ⟨ht.1.le.trans ht'.1,ht'.2⟩
    refine ⟨hi,(hS _ (e.map_target hi)).mpr ?_⟩
    rw [e.right_inv hi]
    exact ⟨rfl,ht'.1⟩
  have hzero := (fun x hxs hx => ((hS x hx).mp hxs).1)
  obtain ⟨A,hl,hr,hA⟩ := fiber_interval e hzero ht.2 hf
  refine ⟨A,Subtype.ext ?_,?_⟩
  · rw [hl,hA 0 (left_mem_Icc.mpr ht.2.le),← he,e.left_inv hx]
  · rw [hl,hr]
    apply open_fiber_image e hzero (isOpen_Iio (a := r))
    · intro y hy hy'
      exact ⟨fun h => ⟨((hS y hy').mp hy).2,h⟩,fun h => h.2⟩
    · intro t ht
      have ht' := Ico_subset_Icc_self ht
      exact ⟨(hf _ ht').1,hA t ht'⟩

theorem single_ray_impossible [T2Space X] (hS : IsCompact S) (hp : p ∈ S)
    (h₀ : StraightAt V S p (Ici 0)) (h : ∀ x ∈ S, x ≠ p → StraightAt V S x univ) : False := by
  let _ := isCompact_iff_compactSpace.mp hS
  obtain ⟨A,ha,ho⟩ := StraightAt.endpoint_chart (x := ⟨p,hp⟩) h₀
  apply single_endpoint A ha ho
  intro x hx
  exact StraightAt.interior_chart (x := x) (h x x.property fun he => hx (Subtype.ext he))

end CheegerColding.Parity