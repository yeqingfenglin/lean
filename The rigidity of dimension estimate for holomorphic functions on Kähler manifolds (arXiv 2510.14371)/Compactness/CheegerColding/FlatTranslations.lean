import CheegerColding.FlatProjection

/-!
# A product from translations parallel to a flat

One can replace the base coordinate by any prescribed point while
leaving squared distance minus squared base distance unchanged.
This identity produces the global product and identifies the zero
fiber without assuming a composition law for translations.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {Y E : Type*} [MetricSpace Y] [MetricSpace E] [Zero E]

def HasFlatTranslations (π : Y → E) : Prop :=
  ∀ x : Y, ∀ a : E, ∃ z : Y, π z = a ∧ ∀ y : Y,
    dist z y ^ 2 = dist x y ^ 2 - dist (π x) (π y) ^ 2 + dist a (π y) ^ 2

abbrev FlatFiber (π : Y → E) := {x : Y // π x = 0}

theorem HasFlatTranslations.product {π : Y → E} (h : HasFlatTranslations π) :
    ∃ e : Y ≃ᵢ WithLp 2 (E × FlatFiber π), (∀ x, (e x).fst = π x) ∧
      ∀ z : FlatFiber π, e z.val = WithLp.toLp 2 (0,z) := by
  choose T ht hd using h
  let q (x : Y) : FlatFiber π := ⟨T x 0,ht x 0⟩
  let f (x : Y) := WithLp.toLp 2 (π x,q x)
  let g (z : WithLp 2 (E × FlatFiber π)) := T z.snd.val z.fst
  have hp (x : Y) (z : FlatFiber π) :
      dist (q x) z ^ 2 = dist x z.val ^ 2 - dist (π x) 0 ^ 2 := by
    change dist (T x 0) z.val ^ 2 = _
    rw [hd,z.property,dist_self]
    ring
  have hi : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,prod_dist_sq]
    change dist (π x) (π y) ^ 2 + dist (q x) (q y) ^ 2 = _
    rw [hp,dist_comm x (q y).val]
    change _ + (dist (T y 0) x ^ 2 - _) = _
    rw [hd,dist_comm y x,dist_comm (π y) (π x),dist_comm (0 : E)]
    ring
  have hr (z : WithLp 2 (E × FlatFiber π)) : f (g z) = z := by
    have hh : π (g z) = z.fst := ht _ _
    apply WithLp.ofLp_injective 2
    refine Prod.ext hh ?_
    change q (g z) = z.snd
    rw [← dist_eq_zero,← sq_eq_zero_iff,hp,hh]
    unfold g
    rw [hd,z.snd.property,dist_self,dist_self]
    ring
  refine ⟨IsometryEquiv.mk' f g hr hi,fun x => rfl,?_⟩
  intro z
  change f z.val = _
  apply WithLp.ofLp_injective 2
  refine Prod.ext z.property ?_
  change q z.val = z
  rw [← dist_eq_zero,← sq_eq_zero_iff,hp,z.property,dist_self,dist_self,sub_self]

end CheegerColding