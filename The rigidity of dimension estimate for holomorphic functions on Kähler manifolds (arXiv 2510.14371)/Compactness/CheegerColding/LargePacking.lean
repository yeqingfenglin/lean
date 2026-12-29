import CheegerColding.ShrinkingCover
import CheegerColding.Packing

/-!
# High dimension forces many separated points

Work in the subset with its induced metric. If the asserted packing
fails at every sufficiently small scale, greedy nets can be iterated
inside this subset and give the forbidden dimension upper bound.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] [SecondCountableTopology Y]
    {R t : ℝ} {N : ℕ} {d : ℝ≥0} {A : Set Y}

theorem large_packing (hA : (d:ℝ≥0∞) < dimH A)
    (hR : 0 < R) (ht : t ∈ Ioo (0:ℝ) 1) (hd : (N:ℝ) * t^(d:ℝ) ≤ 1) :
    ∃ x ∈ A, ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∃ u : Fin (N+1) → Y,
      (∀ a, u a ∈ A) ∧ (∀ a, dist (u a) x ≤ r) ∧
      ∀ a b, a ≠ b → t*r < dist (u a) (u b) := by
  classical
  by_contra hn
  have hs : ShrinkingCover A N t R := by
    intro x r hr hr'
    suffices hh : ∀ S : Finset A, (∀ z ∈ S, dist z x ≤ r) →
        (∀ z ∈ S, ∀ w ∈ S, z ≠ w → t*r < dist z w) → S.card ≤ N by
      obtain ⟨S,hS,_,hc⟩ := net_of_packing x (mul_pos ht.1 hr) N hh
      exact ⟨S,hS,hc⟩
    intro S hb hsep
    by_contra! hcard
    let e := (Fintype.equivFin S).symm
    have hN : N+1 ≤ Fintype.card S := by simpa using Nat.succ_le_of_lt hcard
    let v := e ∘ Fin.castLE hN
    have hv : Function.Injective v := e.injective.comp (Fin.castLE_injective hN)
    refine hn ⟨x.val,x.property,r,hr,hr',fun a => (v a).val.val,fun a => (v a).val.property,
      fun a => hb _ (v a).property,?_⟩
    intro a b hab
    exact hsep _ (v a).property _ (v b).property (fun he => hab (hv (Subtype.ext he)))
  have hdim : (d:ℝ≥0∞) < dimH (univ : Set A) := by
    rw [← isometry_subtype_coe.dimH_image,image_univ,Subtype.range_coe]
    exact hA
  obtain ⟨x,_,hx⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH hdim
  exact (hx _ (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hR))).not_ge
    (hs.ball_dimension hR ht hd x)

end CheegerColding