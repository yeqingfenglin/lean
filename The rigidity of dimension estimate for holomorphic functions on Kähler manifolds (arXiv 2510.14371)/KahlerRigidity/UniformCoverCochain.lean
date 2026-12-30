import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

/-!
# Cochains on vertex lists

Use augmented simplicial cochains on ordered tuples of vertices. Only
their values on sufficiently small tuples will enter the covering
argument. The coboundary and the prism operator are recursive on lists.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace KahlerRigidity.CoverCochain

variable {X Y R : Type*} [AddCommGroup R]

abbrev Cochain (X R : Type*) := List X → R

def front (x : X) (f : Cochain X R) : Cochain X R := fun l => f (x :: l)

def d (f : Cochain X R) : List X → R
  | [] => 0
  | x :: l => f l - d (front x f) l

@[simp] theorem d_nil (f : Cochain X R) : d f [] = 0 := rfl

theorem d_cons (f : Cochain X R) (x : X) (l : List X) :
    d f (x :: l) = f l - d (front x f) l := rfl

theorem d_zero : d (0 : Cochain X R) = 0 := by
  funext l
  induction l with
  | nil => rfl
  | cons x l ih => rw [d_cons,show front x (0 : Cochain X R) = 0 from rfl,ih]; simp

theorem d_sub (f g : Cochain X R) : d (f - g) = d f - d g := by
  funext l
  induction l generalizing f g with
  | nil => simp
  | cons x l ih =>
    rw [d_cons,show front x (f-g) = front x f - front x g from rfl,ih]
    simp only [Pi.sub_apply,d_cons]
    abel

theorem d_add (f g : Cochain X R) : d (f + g) = d f + d g := by
  funext l
  induction l generalizing f g with
  | nil => simp
  | cons x l ih =>
    rw [d_cons,show front x (f+g) = front x f + front x g from rfl,ih]
    simp only [Pi.add_apply,d_cons]
    abel

theorem d_sum {ι : Type*} (s : Finset ι) (f : ι → Cochain X R) :
    d (∑ i ∈ s, f i) = ∑ i ∈ s, d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [d_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha,d_add,ih]

theorem d_d (f : Cochain X R) : d (d f) = 0 := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [d_cons,show front x (d f) = f - d (front x f) from rfl,d_sub,Pi.sub_apply,ih]
    simp

def pull (a : X → Y) (f : Cochain Y R) : Cochain X R := fun l => f (l.map a)

theorem d_pull (a : X → Y) (f : Cochain Y R) : d (pull a f) = pull a (d f) := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [d_cons,show front x (pull a f) = pull a (front (a x) f) from rfl,ih]
    rfl

def prism (a b : X → Y) (f : Cochain Y R) : List X → R
  | [] => 0
  | x :: l => f (a x :: b x :: l.map b) - prism a b (front (a x) f) l

theorem prism_sub (a b : X → Y) (f g : Cochain Y R) :
    prism a b (f-g) = prism a b f - prism a b g := by
  funext l
  induction l generalizing f g with
  | nil => simp [prism]
  | cons x l ih =>
    rw [prism,show front (a x) (f-g) = front (a x) f - front (a x) g from rfl,ih]
    simp only [Pi.sub_apply,prism]
    abel

/-- Chain homotopy between two vertex maps. -/
theorem d_prism (a b : X → Y) (f : Cochain Y R) :
    d (prism a b f) + prism a b (d f) = pull b f - pull a f := by
  funext l
  induction l generalizing f with
  | nil => simp [pull,prism]
  | cons x l ih =>
    have h := ih (front (a x) f)
    have he : front x (prism a b f) =
        pull b (front (b x) (front (a x) f)) - prism a b (front (a x) f) := rfl
    rw [Pi.add_apply,d_cons,he,d_sub,d_pull,Pi.sub_apply,prism,
      show front (a x) (d f) = f - d (front (a x) f) from rfl,prism_sub,Pi.sub_apply,
      d_cons,d_cons]
    simp only [Pi.add_apply,Pi.sub_apply,pull,List.map_cons] at h ⊢
    simp only [front] at h ⊢
    rw [eq_sub_of_add_eq h]
    abel

def Lies (l : List X) (S : Set X) : Prop := ∀ x ∈ l, x ∈ S

theorem Lies.tail {x : X} {l : List X} {S : Set X} (h : Lies (x::l) S) : Lies l S :=
  fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem Lies.head {x : X} {l : List X} {S : Set X} (h : Lies (x::l) S) : x ∈ S :=
  h _ (List.mem_cons_self ..)

theorem Lies.cons {x : X} {l : List X} {S : Set X} (h : Lies l S) (hx : x ∈ S) :
    Lies (x::l) S := by
  intro y hy
  rcases List.mem_cons.mp hy with h|h'
  · exact h.symm ▸ hx
  exact h y h'

theorem Lies.map {l : List X} {S : Set X} {T : Set Y} {a : X → Y}
    (h : Lies l S) (ha : Set.MapsTo a S T) : Lies (l.map a) T := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact ha (h x hx)

theorem d_congr {S : Set X} {l : List X} (hl : Lies l S)
    {f g : Cochain X R} (he : ∀ t, Lies t S → t.length + 1 = l.length → f t = g t) :
    d f l = d g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons x l ih =>
    rw [d_cons,d_cons,he l hl.tail rfl,ih hl.tail]
    exact fun t ht he' => he _ (ht.cons hl.head) (by simp [he'])

theorem prism_zero {S : Set X} {T : Set Y} {l : List X} (hl : Lies l S)
    {a b : X → Y} (ha : Set.MapsTo a S T) (hb : Set.MapsTo b S T)
    {f : Cochain Y R} (he : ∀ t, Lies t T → t.length = l.length + 1 → f t = 0) :
    prism a b f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [prism,he _ (((hl.tail.map hb).cons (hb hl.head)).cons (ha hl.head)) (by simp),
      ih hl.tail,sub_zero]
    exact fun t ht he' => he _ (ht.cons (ha hl.head)) (by simp [he'])

end KahlerRigidity.CoverCochain
