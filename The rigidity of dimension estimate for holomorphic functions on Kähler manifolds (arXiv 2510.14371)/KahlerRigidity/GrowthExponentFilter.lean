import KahlerRigidity.GrowthExponentBasic

/-!
# Complements for the strict growth filtration

At degree zero the complement consists of constants. Each nonzero
element of a higher complement has exactly its indexing degree.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Metric Filter Real
open scoped Topology

namespace KahlerRigidity.Liu.GrowthApproximation
open KahlerRigidity.CheegerColding

variable {X : Type*} [MetricSpace X]
  {A : Subalgebra ℂ (X → ℂ)} {p : X} {f : X → ℂ} {d : ℕ} {α β : ℝ}

def growthBelow (A : Subalgebra ℂ (X → ℂ)) (p : X) (α : ℝ) :
    Submodule ℂ (X → ℂ) where
  carrier := {f | f = 0 ∨ ∃ β : ℝ, 0 ≤ β ∧ β < α ∧ f ∈ realGrowth A p β}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro f g (rfl|⟨a,ha,ha',hf⟩) hg
    · rwa [zero_add]
    rcases hg with rfl|⟨b,hb,hb',hg⟩
    · rw [add_zero]
      exact Or.inr ⟨_,ha,ha',hf⟩
    exact Or.inr ⟨max a b,ha.trans (le_max_left _ _),max_lt ha' hb',
      (realGrowth A p _).add_mem (realGrowth_mono A p (le_max_left _ _) hf)
        (realGrowth_mono A p (le_max_right _ _) hg)⟩
  smul_mem' := by
    rintro c f (rfl|⟨a,ha,ha',hf⟩)
    · exact Or.inl (smul_zero _)
    exact Or.inr ⟨_,ha,ha',(realGrowth A p _).smul_mem _ hf⟩

theorem growthBelow_le (A : Subalgebra ℂ (X → ℂ)) (p : X) (α : ℝ) :
    growthBelow A p α ≤ realGrowth A p α := by
  rintro f (rfl|⟨a,_,ha,hf⟩)
  · exact Submodule.zero_mem _
  exact realGrowth_mono A p ha.le hf

theorem degree_lt_of_below (hf : f ∈ growthBelow A p α) (hn : f ≠ 0) :
    sInf (exponents p f) < α := by
  obtain ⟨a,ha,ha',hf'⟩ := Or.resolve_left hf hn
  exact (degree_le ((mem_realGrowth ha).mp hf').2).trans_lt ha'

def growthLayer (A : Subalgebra ℂ (X → ℂ)) (p : X) (α : ℝ) :
    Submodule ℂ (X → ℂ) :=
  realGrowth A p α ⊓ (growthBelow A p α).exists_isCompl.choose

theorem growthLayer_le (A : Subalgebra ℂ (X → ℂ)) (p : X) (α : ℝ) :
    growthLayer A p α ≤ realGrowth A p α := inf_le_left

theorem growthLayer_disjoint (A : Subalgebra ℂ (X → ℂ)) (p : X) (α : ℝ) :
    Disjoint (growthBelow A p α) (growthLayer A p α) :=
  (growthBelow A p α).exists_isCompl.choose_spec.disjoint.mono_right inf_le_right

theorem growthLayer_split (hf : f ∈ realGrowth A p α) :
    ∃ g ∈ growthBelow A p α, ∃ w ∈ growthLayer A p α, g+w = f := by
  have hmem : f ∈ growthBelow A p α ⊔ (growthBelow A p α).exists_isCompl.choose := by
    rw [(growthBelow A p α).exists_isCompl.choose_spec.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨g,hg,w,hw,he⟩ := Submodule.mem_sup.mp hmem
  refine ⟨g,hg,w,⟨?_,hw⟩,he⟩
  have hh := (realGrowth A p α).sub_mem hf (growthBelow_le A p α hg)
  rwa [← he,add_sub_cancel_left] at hh

theorem growthLayer_zero (hg : UniformGradient A) (p : X) (f : X → ℂ) :
    f ∈ growthLayer A p 0 ↔ ∀ x, f x = f p := by
  refine ⟨fun hf => realGrowth_zero hg hf.1,?_⟩
  intro h
  have he : f = fun _ => f p := funext h
  have hf : f ∈ realGrowth A p 0 := by
    refine ⟨?_,‖f p‖,norm_nonneg _,fun y => ?_⟩
    · rw [he]
      exact A.algebraMap_mem (f p)
    rw [h y,rpow_zero,mul_one]
  obtain ⟨g,hg,w,hw,e⟩ := growthLayer_split hf
  have hz : g = 0 := by
    rcases hg with hz|⟨a,ha,ha',_⟩
    · exact hz
    exact (ha.not_gt ha').elim
  rwa [← e,hz,zero_add]


theorem growthLayer_independent {S : Finset ℝ} (hS : ∀ α ∈ S, 0 ≤ α)
    (v : ℝ → X → ℂ) (hv : ∀ α ∈ S, v α ∈ growthLayer A p α)
    (hs : ∑ α ∈ S, v α = 0) : ∀ α ∈ S, v α = 0 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have hn : a ∉ S := fun h => (ha _ h).false
    have hb : (∑ α ∈ S, v α) ∈ growthBelow A p a := by
      apply Submodule.sum_mem
      intro α hα
      have hm : α ∈ insert a S := Finset.mem_insert_of_mem hα
      exact Or.inr ⟨α,hS _ hm,ha _ hα,(hv _ hm).1⟩
    rw [Finset.sum_insert hn] at hs
    have hz : v a = 0 := Submodule.disjoint_def.mp (growthLayer_disjoint A p a) _
      (by rw [eq_neg_of_add_eq_zero_left hs]; exact Submodule.neg_mem _ hb)
      (hv a (Finset.mem_insert_self _ _))
    rw [hz,zero_add] at hs
    intro α hα
    rcases Finset.mem_insert.mp hα with rfl | hh
    · exact hz
    exact ih (fun _ h => hS _ (Finset.mem_insert_of_mem h))
      (fun _ h => hv _ (Finset.mem_insert_of_mem h)) hs _ hh

variable [ProperSpace X]

theorem growthLayer_degree (ht : ThreeCircle p A) (hc : ∀ g ∈ A, Continuous g)
    (ha : 0 ≤ α) (hf : f ∈ growthLayer A p α) (hn : f ≠ 0) :
    sInf (exponents p f) = α := by
  obtain ⟨hf',he⟩ := (mem_realGrowth ha).mp (growthLayer_le A p α hf)
  refine le_antisymm (degree_le he) (le_of_not_gt fun hlt => ?_)
  have hl := degree_mem ht hf' (hc _ hf') hn ⟨_,he⟩
  exact hn (Submodule.disjoint_def.mp (growthLayer_disjoint A p α) f
    (Or.inr ⟨_,hl.1,hlt,(mem_realGrowth hl.1).mpr ⟨hf',hl⟩⟩) hf)

end KahlerRigidity.Liu.GrowthApproximation
