import KahlerRigidity.UniformEulerProps

/-!
# Projections and top degree terms

Each projection is extended to the ambient function space for ease of
composition. Only its values on the truncation matter. The top projection
of a filtered operator applied to a function only depends on its top term.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open PoincareMT Set Metric Filter Real
open scoped Manifold ContDiff Topology

namespace KahlerRigidity.UniformEuler

open CheegerColding Liu Liu.GrowthApproximation UniformDerivation

variable {X : Type*} [MetricSpace X]
  {A : Subalgebra ℂ (X → ℂ)} {p : X} {f : X → ℂ} {d : ℕ} {α β : ℝ}
  {L : Module.End ℂ (X → ℂ)}

variable (S : GrowthSplitting A p d)

/-- Any extension of the layer projection will do. -/
def proj (a : ℝ) : Module.End ℂ (X → ℂ) :=
  Classical.choose (S.proj a).exists_extend

theorem proj_eq (a : ℝ) (v : growthSpace A p d) :
    proj S a v.val = S.proj a v :=
  DFunLike.congr_fun (Classical.choose_spec (S.proj a).exists_extend) v

theorem proj_space (ha : α ∈ S.degrees) (hb : β ∈ S.degrees)
    (hf : f ∈ S.space β) :
    proj S α f = if α = β then f else 0 :=
  (proj_eq S α ⟨f,S.le _ hb hf⟩).trans (S.proj_of_mem ha hb hf)

theorem proj_below (ha : α ∈ S.degrees) (hb : 0 ≤ β) (hba : β < α)
    (hf : f ∈ realGrowth A p β) : proj S α f = 0 := by
  suffices h : realGrowth A p β ≤ (proj S α).ker from h hf
  rw [S.filtered β hb (hba.le.trans (S.bounded _ ha))]
  refine iSup_le fun b => iSup_le fun hb' => iSup_le fun hle => ?_
  intro g hg
  exact (proj_space S ha hb' hg).trans (if_neg (hle.trans_lt hba).ne')

theorem top_term (hf : f ∈ growthSpace A p d) (hn : ∃ x y, f x ≠ f y) :
    ∃ α ∈ S.degrees, 0 < α ∧ proj S α f ∈ S.space α ∧ proj S α f ≠ 0 ∧
      ∀ L ∈ filtered A p d, proj S α (L f) = proj S α (L (proj S α f)) := by
  classical
  let v : growthSpace A p d := ⟨f,hf⟩
  let s := S.degrees.filter fun a => S.proj a v ≠ 0
  have he : ∑ a ∈ s, S.proj a v = f := by
    change _ = v.val
    refine Eq.trans ?_ (S.sum_proj v)
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro a ha h
    exact Classical.byContradiction fun h' => h (Finset.mem_filter.mpr ⟨ha,h'⟩)
  have hs : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at he
    obtain ⟨x,y,hxy⟩ := hn
    exact hxy (by rw [←he]; rfl)
  let a := s.max' hs
  have ha : a ∈ s := Finset.max'_mem _ hs
  obtain ⟨ha',hne⟩ := Finset.mem_filter.mp ha
  have hpos : 0 < a := by
    by_contra! hh
    obtain ⟨x,y,hxy⟩ := hn
    apply hxy
    rw [←he,Finset.sum_apply,Finset.sum_apply]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' := (Finset.mem_filter.mp hb).1
    have hz : b = 0 := le_antisymm ((Finset.le_max' _ _ hb).trans hh) (S.nonneg _ hb')
    subst b
    have hc := (S.zero_space _).mp (S.proj_mem _ hb' v)
    exact (hc x).trans (hc y).symm
  have hp : proj S a f = S.proj a v := proj_eq S a v
  refine ⟨a,ha',hpos,?_,?_,?_⟩
  · rw [hp]; exact S.proj_mem _ ha' _
  · rwa [hp]
  intro L hL
  rw [hp]
  conv_lhs => rw [←he,map_sum,map_sum]
  apply Finset.sum_eq_single_of_mem a ha
  intro b hb hba
  have hb' := (Finset.mem_filter.mp hb).1
  exact proj_below S ha' (S.nonneg _ hb') (lt_of_le_of_ne (Finset.le_max' _ _ hb) hba)
    (hL b (S.nonneg _ hb') (S.bounded _ hb') _ (S.space_le_realGrowth hb' (S.proj_mem _ hb' v)))

end KahlerRigidity.UniformEuler
