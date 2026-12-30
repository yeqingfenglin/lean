import KahlerRigidity.UniformCoverCyclic

/-!
# A cohomological obstruction to a free cyclic action

A selector of norm one gives cochains in every degree. If one of their
coboundaries vanishes on sufficiently small tuples, local exactness on
successively smaller compact sets descends the vanishing to degree zero.
There the norm of a constant modulo the group order is zero, whereas
the norm of the selector is one.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Set Filter Metric Function
open scoped Topology

namespace KahlerRigidity.CoverCochain.Cycle

variable {X : Type*} [MetricSpace X] {k n : ℕ} (C : Cycle X k)
    {A B : Set X} {f g w : Cochain X (ZMod k)}

def flag : ℕ → Bool
  | 0 => true
  | n+1 => !(flag n)

def stage (w : Cochain X (ZMod k)) : ℕ → Cochain X (ZMod k)
  | 0 => fun l => if l.length = 1 then w l else 0
  | n+1 => C.solve w (flag (n+1)) (d (stage w n))

theorem stage_succ (w : Cochain X (ZMod k)) (n : ℕ) : C.stage w (n+1) =
    C.solve w (flag (n+1)) (d (C.stage w n)) := rfl

theorem stage_one (hA : MapsTo C.T A A) (hw : C.selector A w) :
    NearEq A 1 (C.op true (C.stage w 0)) 1 := by
  have he : NearEq A 1 (C.stage w 0) w :=
    ⟨1,one_pos,fun _ _ _ l _ hl => if_pos hl⟩
  exact (C.near_op hA he true).trans (hw 0)

theorem stage_step (hA : MapsTo C.T A A) (hw : C.selector A w) (n : ℕ) :
    NearEq A (n+2) (C.op (flag (n+1)) (C.stage w (n+1))) (d (C.stage w n)) := by
  induction n with
  | zero =>
    rw [C.stage_succ]
    apply C.near_solve hA hw
    change NearEq A 2 (C.op true (d (C.stage w 0))) 0
    have h := (C.stage_one hA hw).coboundary
    rw [C.d_op] at h
    exact h.trans ⟨1,one_pos,fun _ _ _ l _ hl => by
      obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp hl
      simp [d_cons,front]⟩
  | succ n ih =>
    rw [C.stage_succ]
    apply C.near_solve hA hw
    have h := ih.coboundary
    rw [C.d_op,d_d] at h
    rw [show (!(flag (n+1+1))) = flag (n+1) by simp only [flag,Bool.not_not]]
    exact h

def Essential (A : Set X) (n : ℕ) (b : Bool) (f : Cochain X (ZMod k)) : Prop :=
  ∀ g h : Cochain X (ZMod k), ¬ NearEq A n (f - C.op (!b) g) (d h)

theorem essential_zero (hA : MapsTo C.T A A) (hne : A.Nonempty) (hw : C.selector A w) :
    C.Essential A 1 true (C.stage w 0) := by
  let _ : Fact (1 < k) := ⟨C.large⟩
  obtain ⟨x,hx⟩ := hne
  intro g h he
  have ha := C.near_op hA he true
  rw [C.op_sub,C.op_op,sub_zero,← C.d_op] at ha
  have h₁ := (C.stage_one hA hw).one hx
  have h₂ := ha.one hx
  change C.norm (C.stage w 0) [x] = 1 at h₁
  change C.norm (C.stage w 0) [x] = d (C.norm h) [x] at h₂
  rw [h₁,d_cons,d_nil,sub_zero] at h₂
  have h₀ : C.norm h [] = 0 := by simp [norm,partialSum,rot,nsmul_eq_mul]
  exact one_ne_zero (h₂.trans h₀)

theorem essential_step (hA : MapsTo C.T B B) (hw : C.selector B w)
    (hexact : ∀ (n : ℕ) (f : Cochain X (ZMod k)),
      NearEq B (n+1) (d f) 0 → ∃ g : Cochain X (ZMod k), NearEq A n f (d g))
    (hess : C.Essential A (n+1) (flag n) (C.stage w n)) :
    C.Essential B (n+2) (flag (n+1)) (C.stage w (n+1)) := by
  intro g h he
  have h₁ := C.stage_step hA hw n
  have h₂ := he
  rw [show (!(flag (n+1))) = flag n by simp only [flag,Bool.not_not]] at h₂
  obtain ⟨j,hj⟩ := hexact _ _ (show NearEq B (n+2)
    (d (C.stage w n - C.op (flag (n+1)) h)) 0 from by
      rw [d_sub,C.d_op]
      have hh := C.near_op hA h₂ (flag (n+1))
      rw [C.op_sub,← show (!(flag (n+1))) = flag n by simp only [flag,Bool.not_not],C.op_op,sub_zero] at hh
      have hr := h₁.symm.trans hh
      simpa using hr.sub (NearEq.refl B (n+2) (C.op (flag (n+1)) (d h))))
  exact hess h j hj

theorem invariant_compact (C : Cycle X k) (hA : IsCompact A) :
    ∃ B : Set X, IsCompact B ∧ A ⊆ B ∧ MapsTo C.T B B := by
  let B := ⋃ i ∈ Iio k, C.T^[i] '' A
  have hs : A ⊆ B := fun a ha => mem_iUnion₂.mpr
    ⟨0,show 0 < k from Nat.zero_lt_of_lt C.large,a,ha,rfl⟩
  refine ⟨B,(finite_Iio k).isCompact_biUnion
    (fun i _ => hA.image (C.isometry_iterate i).continuous),hs,?_⟩
  intro x hx
  obtain ⟨i,hi,y,hy,rfl⟩ := mem_iUnion₂.mp hx
  rw [← iterate_succ_apply' C.T]
  rcases (Nat.succ_le_of_lt hi).eq_or_lt with he|he
  · rw [he,C.period]
    exact hs hy
  exact mem_iUnion₂.mpr ⟨i+1,he,y,hy,rfl⟩

theorem essential_compact [ContractibleSpace X] (C : Cycle X k) (n : ℕ) :
    ∃ A : Set X, IsCompact A ∧ MapsTo C.T A A ∧
      ∀ w, C.selector A w → C.Essential A (n+1) (flag n) (C.stage w n) := by
  induction n with
  | zero =>
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨A,hA,hs,hm⟩ := C.invariant_compact (isCompact_singleton (x:=x))
    exact ⟨A,hA,hm,fun w hw => C.essential_zero hm ⟨x,hs rfl⟩ hw⟩
  | succ n ih =>
    obtain ⟨A,hA,hm,h⟩ := ih
    obtain ⟨B,hB,hab,hex⟩ := compact_exact (R:=ZMod k) hA
    obtain ⟨S,hS,hbs,hs⟩ := C.invariant_compact hB
    refine ⟨S,hS,hs,fun w hw => C.essential_step hs hw
      (fun n f hz => hex n f (hz.mono hbs)) (h w ?_)⟩
    exact fun i => (hw i).mono (hab.trans hbs)

theorem obstruction [ContractibleSpace X] (C : Cycle X k) (n : ℕ) :
    ∃ A : Set X, IsCompact A ∧ MapsTo C.T A A ∧
      ∀ w, C.selector A w → ¬ NearEq A (n+2) (d (C.stage w n)) 0 := by
  obtain ⟨A,hA,_,h⟩ := C.essential_compact n
  obtain ⟨B,hB,hab,he⟩ := compact_exact (R:=ZMod k) hA
  obtain ⟨S,hS,hbs,hs⟩ := C.invariant_compact hB
  refine ⟨S,hS,hs,fun w hw hz => ?_⟩
  obtain ⟨g,hg⟩ := he (n+1) (C.stage w n) (hz.mono hbs)
  apply h w (fun i => (hw i).mono (hab.trans hbs)) 0 g
  have h₀ : C.op (!(flag n)) 0 = 0 := by
    simpa using (C.op_sub (!(flag n)) 0 0)
  rwa [h₀,sub_zero]

end KahlerRigidity.CoverCochain.Cycle
