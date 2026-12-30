import KahlerRigidity.UniformCoverCochain
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Exactness on compact subsets of a contractible metric space

Each compact set lies in a larger compact set on which local cocycles
restrict to coboundaries on the original set. Nearby times of the
contraction act by the same cohomology map by the prism identity.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

open Set Filter Metric
open scoped Topology unitInterval

namespace KahlerRigidity.CoverCochain

variable {X R : Type*} [MetricSpace X] [AddCommGroup R]
    {A B T : Set X} {n : ℕ} {f g h : Cochain X R}

/-- Uniform agreement on sufficiently small tuples of prescribed size. -/
def NearEq (A : Set X) (n : ℕ) (f g : Cochain X R) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ T ⊆ A, (∀ x ∈ T, ∀ y ∈ T, dist x y < ε) →
    ∀ l, Lies l T → l.length = n → f l = g l

omit [AddCommGroup R] in
theorem NearEq.refl (A : Set X) (n : ℕ) (f : Cochain X R) : NearEq A n f f :=
  ⟨1,one_pos,fun _ _ _ _ _ _ => rfl⟩

omit [AddCommGroup R] in
theorem NearEq.symm (h : NearEq A n f g) : NearEq A n g f := by
  obtain ⟨ε,hε,he⟩ := h
  exact ⟨ε,hε,fun T ht hd l hl hn => (he T ht hd l hl hn).symm⟩

omit [AddCommGroup R] in
theorem NearEq.trans (h₁ : NearEq A n f g) (h₂ : NearEq A n g h) : NearEq A n f h := by
  obtain ⟨ε,hε,he⟩ := h₁
  obtain ⟨δ,hδ,hf⟩ := h₂
  refine ⟨min ε δ,lt_min hε hδ,fun T ht hd l hl hn => ?_⟩
  exact (he T ht (fun x hx y hy => (lt_min_iff.mp (hd x hx y hy)).1) l hl hn).trans
    (hf T ht (fun x hx y hy => (lt_min_iff.mp (hd x hx y hy)).2) l hl hn)

theorem NearEq.sub {f' g' : Cochain X R} (h₁ : NearEq A n f g)
    (h₂ : NearEq A n f' g') : NearEq A n (f-f') (g-g') := by
  obtain ⟨ε,hε,he⟩ := h₁
  obtain ⟨δ,hδ,hf⟩ := h₂
  refine ⟨min ε δ,lt_min hε hδ,fun T ht hd l hl hn => ?_⟩
  exact congrArg₂ (· - ·) (he T ht (fun x hx y hy => (lt_min_iff.mp (hd x hx y hy)).1) l hl hn)
    (hf T ht (fun x hx y hy => (lt_min_iff.mp (hd x hx y hy)).2) l hl hn)

omit [AddCommGroup R] in
theorem NearEq.mono (h : NearEq B n f g) (hsub : A ⊆ B) : NearEq A n f g := by
  obtain ⟨ε,hε,he⟩ := h
  exact ⟨ε,hε,fun T ht => he T (ht.trans hsub)⟩

theorem NearEq.coboundary (h : NearEq A n f g) : NearEq A (n+1) (d f) (d g) := by
  obtain ⟨ε,hε,he⟩ := h
  refine ⟨ε,hε,fun T ht hd l hl hn => d_congr hl ?_⟩
  exact fun t h' h'' => he T ht hd t h' (Nat.add_right_cancel (h''.trans hn))

omit [AddCommGroup R] in
theorem NearEq.one (h : NearEq A 1 f g) {x : X} (hx : x ∈ A) : f [x] = g [x] := by
  obtain ⟨ε,hε,he⟩ := h
  apply he {x} (singleton_subset_iff.mpr hx) _ [x] _ rfl <;> simp [Lies,hε]

/-- Augmentation by the empty tuple includes degree zero in the
exactness statement. -/
theorem compact_exact [ContractibleSpace X] (hA : IsCompact A) :
    ∃ B : Set X, IsCompact B ∧ A ⊆ B ∧ ∀ (n : ℕ) (f : Cochain X R),
      NearEq B (n+1) (d f) 0 → ∃ g : Cochain X R, NearEq A n f (d g) := by
  obtain ⟨p,⟨H⟩⟩ := id_nullhomotopic X
  let C := (univ : Set I) ×ˢ A
  let B := insert p (H '' C)
  have hc : IsCompact C := isCompact_univ.prod hA
  have hm (t : I) (x : X) (hx : x ∈ A) : H (t,x) ∈ B :=
    Or.inr ⟨(t,x),⟨mem_univ _,hx⟩,rfl⟩
  have hsub : A ⊆ B := by
    intro x hx
    exact (show H (0,x) = x from H.apply_zero x) ▸ hm 0 x hx
  refine ⟨B,(hc.image H.continuous).insert _,hsub,fun n f he => ?_⟩
  obtain ⟨ε,hε,he⟩ := he
  obtain ⟨δ,hδ,hH⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous H.continuous.continuousOn) ε hε
  let F : I → X → X := fun t x => H (t,x)
  let S := {t : I | ∃ g : Cochain X R, NearEq A n (pull (F t) f) (d g)}
  have hstep (t u : I) (htu : dist t u < δ) (ht : t ∈ S) : u ∈ S := by
    obtain ⟨g,hg⟩ := ht
    obtain ⟨r,hr,hg⟩ := hg
    refine ⟨g + prism (F t) (F u) f,min r δ,lt_min hr hδ,fun T hT hd l hl hn => ?_⟩
    let W := F t '' T ∪ F u '' T
    have hW : W ⊆ B := union_subset
      (image_subset_iff.mpr fun y hy => hm t y (hT hy))
      (image_subset_iff.mpr fun y hy => hm u y (hT hy))
    have hsmall (x : X) (hx : x ∈ W) (y : X) (hy : y ∈ W) : dist x y < ε := by
      rcases hx with ⟨a,ha,rfl⟩|⟨a,ha,rfl⟩ <;> rcases hy with ⟨b,hb,rfl⟩|⟨b,hb,rfl⟩ <;>
        refine hH (_,a) ⟨mem_univ _,hT ha⟩ (_,b) ⟨mem_univ _,hT hb⟩ ?_ <;>
        rw [Prod.dist_eq] <;> refine max_lt ?_ (lt_min_iff.mp (hd a ha b hb)).2 <;>
        first | exact htu | exact (dist_comm _ _).trans_lt htu | simpa using hδ
    have hpr : prism (F t) (F u) (d f) l = 0 := by
      refine prism_zero (T:=W) hl (fun _ h => Or.inl (mem_image_of_mem _ h))
        (fun _ h => Or.inr (mem_image_of_mem _ h)) ?_
      exact fun l' hl' hl'' => he W hW hsmall l' hl' (by rw [hl'',hn])
    have h := congrFun (d_prism (F t) (F u) f) l
    rw [Pi.add_apply,hpr,add_zero,Pi.sub_apply,hg T hT
      (fun x hx y hy => (lt_min_iff.mp (hd x hx y hy)).1) l hl hn] at h
    rw [d_add,Pi.add_apply,h]
    abel
  have hcl : IsClopen S := by
    constructor
    · refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)
      intro t ht
      filter_upwards [ball_mem_nhds t hδ] with u hu
      exact fun h => ht (hstep u t (mem_ball.mp hu) h)
    refine isOpen_iff_mem_nhds.mpr ?_
    intro t ht
    filter_upwards [ball_mem_nhds t hδ] with u hu
    exact hstep t u (by rw [dist_comm]; exact mem_ball.mp hu) ht
  have h₁ : (1 : I) ∈ S := by
    refine ⟨pull (F 1) (front p f),1,one_pos,fun T hT hd l hl hn => ?_⟩
    have hm : Set.MapsTo (F 1) T {p} := fun x _ => H.apply_one x
    have h := he {p} (singleton_subset_iff.mpr (mem_insert _ _)) (by simp [hε])
      _ ((hl.map hm).cons (mem_singleton p)) (by simp [hn])
    rw [d_cons,Pi.zero_apply] at h
    rw [d_pull]
    exact sub_eq_zero.mp h
  have h₀ : (0 : I) ∈ S := (hcl.eq_univ ⟨1,h₁⟩).symm ▸ mem_univ _
  obtain ⟨g,hg⟩ := h₀
  have hid : F 0 = id := funext fun x => H.apply_zero x
  rw [hid,show pull id f = f from by funext l; simp [pull]] at hg
  exact ⟨g,hg⟩

end KahlerRigidity.CoverCochain
