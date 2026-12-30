import KahlerRigidity.GrowthExponentFilter

/-!
# Decomposing the finite growth space

The degree rank drops after subtracting a representative of the
highest homogeneous quotient. This also identifies every intermediate
real growth space as a partial sum of the same decomposition.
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

variable {S : Finset ℝ} [ProperSpace X]

theorem growthLayer_decompose [FiniteDimensional ℂ (growthSpace A p d)]
    (ht : ThreeCircle p A) (hc : ∀ g ∈ A, Continuous g)
    (hS : ∀ α, α ∈ S ↔ α ∈ growthSpectrum A p d)
    (hf : f ∈ growthSpace A p d) :
    ∃ v : ℝ → X → ℂ, (∀ α, v α ∈ growthLayer A p α) ∧
      (∀ α, sInf (exponents p f) < α → v α = 0) ∧ ∑ α ∈ S, v α = f := by
  classical
  generalize hr : Module.finrank ℂ (realGrowth A p (sInf (exponents p f))) = k
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    by_cases hn : f = 0
    · exact ⟨0,fun _ => Submodule.zero_mem _,fun _ _ => rfl,by simp [hn]⟩
    let a := sInf (exponents p f)
    have ha : a ∈ growthSpectrum A p d := ⟨_,hf,hn,rfl⟩
    have he := degree_mem ht hf.1 (hc _ hf.1) hn ⟨_,HasGrowth.mem_exponents hf.2⟩
    obtain ⟨g,hg,w,hw,hgw⟩ := growthLayer_split ((mem_realGrowth he.1).mpr ⟨hf.1,he⟩)
    have hgf : g ∈ growthSpace A p d := by
      rw [← realGrowth_nat]
      exact realGrowth_mono A p (growthSpectrum.range ha).2 (growthBelow_le A p a hg)
    have hprev : ∃ v : ℝ → X → ℂ, (∀ α, v α ∈ growthLayer A p α) ∧
        (∀ α, a ≤ α → v α = 0) ∧ ∑ α ∈ S, v α = g := by
      by_cases hg₀ : g = 0
      · exact ⟨0,fun _ => Submodule.zero_mem _,fun _ _ => rfl,by simp [hg₀]⟩
      have hlt := degree_lt_of_below hg hg₀
      have hk := growth_rank_lt ht hc
        (degree_nonneg ⟨_,HasGrowth.mem_exponents hgf.2⟩) ha hlt
      obtain ⟨v,hv,hv',hs⟩ := ih _ (hk.trans_eq hr) hgf rfl
      exact ⟨v,hv,fun _ h => hv' _ (hlt.trans_le h),hs⟩
    obtain ⟨v,hv,hv',hs⟩ := hprev
    refine ⟨fun α => v α + (if α = a then w else 0),fun α => ?_,fun α hα => ?_,?_⟩
    · apply Submodule.add_mem _ (hv α)
      split
      · subst α
        exact hw
      exact Submodule.zero_mem _
    · change a < α at hα
      dsimp only
      rw [hv' α hα.le,if_neg hα.ne',zero_add]
    · rw [Finset.sum_add_distrib,hs,Finset.sum_ite_eq' S a,if_pos ((hS a).mpr ha)]
      exact hgw

theorem growthLayer_filtered [FiniteDimensional ℂ (growthSpace A p d)]
    (ht : ThreeCircle p A) (hc : ∀ g ∈ A, Continuous g)
    (hS : ∀ α, α ∈ S ↔ α ∈ growthSpectrum A p d)
    (ha : 0 ≤ α) (had : α ≤ (d:ℝ)) :
    realGrowth A p α = ⨆ β ∈ S, ⨆ (_ : β ≤ α), growthLayer A p β := by
  refine le_antisymm ?_ (iSup_le fun β => iSup_le fun _ => iSup_le fun h =>
    (growthLayer_le A p β).trans (realGrowth_mono A p h))
  intro f hf
  have hf' : f ∈ growthSpace A p d := by
    rw [← realGrowth_nat]
    exact realGrowth_mono A p had hf
  obtain ⟨v,hv,hv',hs⟩ := growthLayer_decompose ht hc hS hf'
  rw [← hs]
  apply Submodule.sum_mem
  intro β hβ
  by_cases h : β ≤ α
  · exact Submodule.mem_iSup_of_mem β (Submodule.mem_iSup_of_mem hβ
      (Submodule.mem_iSup_of_mem h (hv β)))
  rw [hv' _ ((degree_le ((mem_realGrowth ha).mp hf).2).trans_lt (lt_of_not_ge h))]
  exact Submodule.zero_mem _

end KahlerRigidity.Liu.GrowthApproximation
