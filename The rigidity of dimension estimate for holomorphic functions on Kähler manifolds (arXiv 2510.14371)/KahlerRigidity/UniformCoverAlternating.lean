import KahlerRigidity.UniformCoverObstruction
import Mathlib.Data.Finset.Card

/-!
# Alternating cochains and the number of labels

The cochains constructed with a symmetric selector are alternating in
the vertex labels. This includes vanishing on repeated labels even in
characteristic two. A uniform bound on the number of labels on small
tuples now bounds the degree in which the construction can be nonzero.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Set Filter Metric Function

namespace KahlerRigidity.CoverCochain

variable {X Y R : Type*} [AddCommGroup R] {f g : Cochain X R} {a : X → Y}

structure Alternates (a : X → Y) (f : Cochain X R) : Prop where
  congr : ∀ l x y t, a x = a y → f (l ++ x::t) = f (l ++ y::t)
  swap : ∀ l x y t, f (l ++ x::y::t) = -f (l ++ y::x::t)
  zero : ∀ l x y t, a x = a y → f (l ++ x::y::t) = 0

theorem Alternates.cons (h : Alternates a f) (x : X) : Alternates a (front x f) :=
  ⟨fun l => h.congr (x::l),fun l => h.swap (x::l),fun l => h.zero (x::l)⟩

theorem d_neg (f : Cochain X R) : d (-f) = -d f := by
  simpa only [zero_sub,d_zero] using d_sub (0 : Cochain X R) f

theorem Alternates.coboundary (h : Alternates a f) : Alternates a (d f) := by
  constructor
  · intro l x y t he
    induction l generalizing f with
    | nil =>
      have hi : front x f = front y f := funext fun u => h.congr [] x y u he
      simp only [List.nil_append,d_cons,hi]
    | cons z l ih =>
      simp only [List.cons_append,d_cons,h.congr l x y t he,ih (h.cons z)]
  · intro l x y t
    induction l generalizing f with
    | nil =>
      have hi : front y (front x f) = -front x (front y f) :=
        funext fun u => h.swap [] x y u
      simp only [List.nil_append,d_cons,hi,d_neg,Pi.neg_apply]
      unfold front
      abel
    | cons z l ih =>
      rw [List.cons_append,List.cons_append,d_cons,d_cons,h.swap l x y t,ih (h.cons z)]
      abel
  · intro l x y t he
    induction l generalizing f with
    | nil =>
      have hi : front y (front x f) = 0 := funext fun u => h.zero [] x y u he
      have he' : front x f t = f (y::t) := h.congr [] x y t he
      simp only [List.nil_append,d_cons,hi,d_zero,Pi.zero_apply,sub_zero,he',sub_self]
    | cons z l ih =>
      rw [List.cons_append,d_cons,h.zero l x y t he,ih (h.cons z),sub_zero]

theorem Alternates.duplicate (h : Alternates a f) (l t u : List X) (x y : X)
    (he : a x = a y) : f (l ++ x::(t ++ y::u)) = 0 := by
  induction t generalizing l with
  | nil => exact h.zero l x y u he
  | cons z t ih =>
    rw [List.cons_append,h.swap]
    simpa using congrArg Neg.neg (ih (l ++ [z]))

theorem Alternates.nodup (h : Alternates a f) (l : List X) (hn : f l ≠ 0) :
    (l.map a).Nodup := by
  induction l generalizing f with
  | nil => simp
  | cons x t ih =>
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih (h.cons x) hn⟩
    intro he
    obtain ⟨y,hy,hy'⟩ := List.mem_map.mp he
    obtain ⟨u,v,rfl⟩ := List.append_of_mem hy
    exact hn (h.duplicate [] u v x y hy'.symm)

theorem Alternates.pull (h : Alternates a f) {T : X → X}
    (he : ∀ x y, a x = a y → a (T x) = a (T y)) : Alternates a (pull T f) := by
  constructor
  · intro l x y t hxy
    simpa [CoverCochain.pull] using h.congr (l.map T) _ _ (t.map T) (he x y hxy)
  · intro l x y t
    simpa [CoverCochain.pull] using h.swap (l.map T) (T x) (T y) (t.map T)
  intro l x y t hxy
  simpa [CoverCochain.pull] using h.zero (l.map T) _ _ (t.map T) (he x y hxy)

theorem Alternates.sum {ι : Type*} (s : Finset ι) {u : ι → Cochain X R}
    (h : ∀ i, Alternates a (u i)) : Alternates a (∑ i ∈ s, u i) := by
  constructor
  · intro l x y t he
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (h i).congr l x y t he
  · intro l x y t
    simp only [Finset.sum_apply,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => (h i).swap l x y t
  intro l x y t he
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => (h i).zero l x y t he

structure Symmetric (a : X → Y) (f : Cochain X R) : Prop where
  congr : ∀ l x y t, a x = a y → f (l ++ x::t) = f (l ++ y::t)
  swap : ∀ l x y t, f (l ++ x::y::t) = f (l ++ y::x::t)

omit [AddCommGroup R] in
theorem Symmetric.pull (h : Symmetric a f) {T : X → X}
    (he : ∀ x y, a x = a y → a (T x) = a (T y)) : Symmetric a (pull T f) := by
  constructor
  · intro l x y t hxy
    simpa [CoverCochain.pull] using h.congr (l.map T) _ _ (t.map T) (he x y hxy)
  intro l x y t
  simpa [CoverCochain.pull] using h.swap (l.map T) (T x) (T y) (t.map T)

variable {k : ℕ} {u v : Cochain X (ZMod k)}

theorem Symmetric.mul (hu : Symmetric a u) (hv : Alternates a v) :
    Alternates a (u*v) := by
  constructor
  · intro l x y t h
    simp only [Pi.mul_apply,hu.congr l x y t h,hv.congr l x y t h]
  · intro l x y t
    rw [Pi.mul_apply,Pi.mul_apply,hu.swap,hv.swap,mul_neg]
  intro l x y t h
  simp [hv.zero l x y t h]

namespace Cycle

variable [MetricSpace X] (C : Cycle X k)

theorem solve_alternates (b : Bool) (hu : Symmetric a u) (hv : Alternates a v)
    (he : ∀ i x y, a x = a y → a (C.T^[i] x) = a (C.T^[i] y)) :
    Alternates a (C.solve u b v) := by
  cases b
  · have hh : C.weighted u v = ∑ i ∈ Finset.range k,
        (pull (C.T^[i]) u * ∑ j ∈ Finset.range i, pull (C.T^[j]) v) := by
      funext l
      simp [weighted,partialSum,rot,Finset.sum_apply,pull]
    rw [solve,if_neg Bool.false_ne_true,hh]
    exact Alternates.sum _ fun i => (hu.pull (he i)).mul (Alternates.sum _ fun j => hv.pull (he j))
  exact hu.mul hv

theorem stage_alternates (hu : Symmetric a u)
    (he : ∀ i x y, a x = a y → a (C.T^[i] x) = a (C.T^[i] y))
    (n : ℕ) : Alternates a (C.stage u n) := by
  induction n with
  | zero =>
    constructor
    · intro l x y t h
      simp only [stage,List.length_append,List.length_cons,hu.congr l x y t h]
    · intro l x y t
      simp [stage,show l.length + (t.length + 1 + 1) ≠ 1 by omega]
    intro l x y t h
    simp [stage,show l.length + (t.length + 1 + 1) ≠ 1 by omega]
  | succ n ih => exact C.solve_alternates _ hu ih.coboundary he

/-- A uniform bound on the number of labels contradicts the obstruction
on a suitable compact subset. -/
theorem no_selector [ContractibleSpace X] (C : Cycle X k) (Y : Type*) (n : ℕ) :
    ∃ A : Set X, IsCompact A ∧ MapsTo C.T A A ∧
      ∀ (a : X → Y) (w : Cochain X (ZMod k)), C.selector A w → Symmetric a w →
      (∀ i x y, a x = a y → a (C.T^[i] x) = a (C.T^[i] y)) →
      ∀ ε > (0:ℝ), ¬ (∀ T ⊆ A, (∀ x ∈ T, ∀ y ∈ T, dist x y < ε) →
        ∃ S : Finset Y, S.card ≤ n ∧ ∀ x ∈ T, a x ∈ S) := by
  classical
  obtain ⟨A,hA,hT,h⟩ := C.obstruction n
  refine ⟨A,hA,hT,fun a w hw hs he ε hε hcount => h w hw
    ⟨ε,hε,fun T ht hd l hl hn => ?_⟩⟩
  by_contra hne
  have hnod := (C.stage_alternates hs he n).coboundary.nodup l hne
  obtain ⟨S,hS,hmem⟩ := hcount T ht hd
  have hsub : (l.map a).toFinset ⊆ S := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact hmem x (hl x hx)
  have hle := (Finset.card_le_card hsub).trans hS
  rw [List.toFinset_card_of_nodup hnod,List.length_map,hn] at hle
  omega

end Cycle

end KahlerRigidity.CoverCochain
