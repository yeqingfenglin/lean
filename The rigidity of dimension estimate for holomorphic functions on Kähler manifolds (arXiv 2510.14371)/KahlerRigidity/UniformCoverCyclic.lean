import KahlerRigidity.UniformCoverExact
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Cyclic operators for the covering obstruction

The difference and norm operators alternate in the cyclic resolution.
An orbit selector of norm one produces explicit primitives for both
operators by weighted partial sums along the orbit.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Set Filter Metric Function
open scoped Topology

namespace KahlerRigidity.CoverCochain

/-- An isometric cyclic action with all orbits of the same length. -/
structure Cycle (X : Type*) [MetricSpace X] (k : ℕ) where
  T : X → X
  isom : Isometry T
  period : T^[k] = id
  large : 1 < k
  free : ∀ i, 0 < i → i < k → ∀ x, T^[i] x ≠ x

namespace Cycle

variable {X : Type*} [MetricSpace X] {k n : ℕ} (C : Cycle X k)
    {A : Set X} {f g w : Cochain X (ZMod k)}

def rot (i : ℕ) (l : List X) := l.map (C.T^[i])

@[simp] theorem rot_zero (l : List X) : C.rot 0 l = l := by simp [rot]

@[simp] theorem rot_period (l : List X) : C.rot k l = l := by simp [rot,C.period]

theorem rot_succ (i : ℕ) (l : List X) :
    C.rot (i+1) l = C.rot i (C.rot 1 l) := by
  simp [rot,iterate_succ]

theorem rot_succ' (i : ℕ) (l : List X) :
    C.rot (i+1) l = C.rot 1 (C.rot i l) := by
  unfold rot
  rw [List.map_map,iterate_succ' C.T i,iterate_one]

def partialSum (f : Cochain X (ZMod k)) (i : ℕ) (l : List X) :=
  ∑ j ∈ Finset.range i, f (C.rot j l)

def norm (f : Cochain X (ZMod k)) := C.partialSum f k

def diff (f : Cochain X (ZMod k)) (l : List X) := f l - f (C.rot 1 l)

def weighted (w f : Cochain X (ZMod k)) (l : List X) :=
  ∑ i ∈ Finset.range k, w (C.rot i l) * C.partialSum f i l

def op (b : Bool) (f : Cochain X (ZMod k)) := if b then C.norm f else C.diff f

def solve (w : Cochain X (ZMod k)) (b : Bool) (f : Cochain X (ZMod k)) :=
  if b then w * f else C.weighted w f

def selector (A : Set X) (w : Cochain X (ZMod k)) : Prop :=
  ∀ n, NearEq A (n+1) (C.norm w) 1

theorem norm_shift (f : Cochain X (ZMod k)) (l : List X) :
    C.norm f (C.rot 1 l) = C.norm f l := by
  have h := Finset.sum_range_succ' (fun i => f (C.rot i l)) k
  rw [Finset.sum_range_succ,C.rot_period,C.rot_zero] at h
  refine Eq.trans ?_ (add_right_cancel h).symm
  unfold norm partialSum
  exact Finset.sum_congr rfl fun i _ => congrArg f (C.rot_succ i l).symm

theorem partial_diff (f : Cochain X (ZMod k)) (i : ℕ) (l : List X) :
    C.partialSum (C.diff f) i l = f l - f (C.rot i l) := by
  induction i with
  | zero => simp [partialSum]
  | succ i hi =>
    rw [partialSum,Finset.sum_range_succ,← partialSum,hi,diff,← C.rot_succ']
    abel

theorem op_op (b : Bool) (f : Cochain X (ZMod k)) :
    C.op b (C.op (!b) f) = 0 := by
  funext l
  cases b
  · exact sub_eq_zero.mpr (C.norm_shift f l).symm
  · change C.partialSum (C.diff f) k l = 0
    rw [C.partial_diff,C.rot_period,sub_self]

theorem op_sub (b : Bool) (f g : Cochain X (ZMod k)) :
    C.op b (f - g) = C.op b f - C.op b g := by
  funext l
  cases b
  · simp only [op,Bool.false_eq_true,if_false,diff,Pi.sub_apply]
    abel
  · simp [op,norm,partialSum,Finset.sum_sub_distrib]

theorem d_op (b : Bool) (f : Cochain X (ZMod k)) :
    d (C.op b f) = C.op b (d f) := by
  cases b
  · change d (f - pull (C.T^[1]) f) = d f - pull (C.T^[1]) (d f)
    rw [d_sub,d_pull]
  have h (g : Cochain X (ZMod k)) : C.op true g =
      ∑ i ∈ Finset.range k, pull (C.T^[i]) g := by
    funext l
    simp [op,norm,partialSum,rot,pull,Finset.sum_apply]
  simp only [h,d_sum,d_pull]

theorem diff_weighted (w f : Cochain X (ZMod k)) (l : List X) :
    C.diff (C.weighted w f) l = C.norm w l * f l - w l * C.norm f l := by
  let b (i : ℕ) := w (C.rot i l) * C.partialSum f i l
  have h : C.weighted w f l + w l * C.norm f l =
      C.weighted w f (C.rot 1 l) + C.norm w (C.rot 1 l) * f l := by
    calc
      _ = ∑ i ∈ Finset.range (k+1), b i := by
        rw [Finset.sum_range_succ]
        simp [b,norm,weighted]
      _ = ∑ i ∈ Finset.range k, b (i+1) := by
        rw [Finset.sum_range_succ']
        simp [b,partialSum]
      _ = _ := by
        unfold weighted norm partialSum
        rw [Finset.sum_mul,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        unfold b partialSum
        rw [Finset.sum_range_succ']
        rw [C.rot_succ,C.rot_zero,mul_add]
        rw [show (∑ j ∈ Finset.range i, f (C.rot (j+1) l)) =
          (∑ j ∈ Finset.range i, f (C.rot j (C.rot 1 l))) from
          Finset.sum_congr rfl fun j _ => congrArg f (C.rot_succ j l)]
  rw [C.norm_shift] at h
  unfold diff
  rw [sub_eq_sub_iff_add_eq_add,add_comm (C.norm w l * f l)]
  exact h

theorem weighted_diff (w f : Cochain X (ZMod k)) (l : List X) :
    C.weighted w (C.diff f) l = C.norm w l * f l - C.norm (w*f) l := by
  unfold weighted norm
  simp_rw [C.partial_diff,mul_sub,Finset.sum_sub_distrib]
  simp [partialSum,Finset.sum_mul]

theorem op_solve (b : Bool) (w f : Cochain X (ZMod k))
    (l : List X) (hw : C.norm w l = 1)
    (he : ∀ i < k, C.op (!b) f (C.rot i l) = 0) :
    C.op b (C.solve w b f) l = f l := by
  cases b
  · specialize he 0 (Nat.zero_lt_of_lt C.large)
    rw [C.rot_zero] at he
    change C.norm f l = 0 at he
    change C.diff (C.weighted w f) l = _
    rw [C.diff_weighted,he,hw,one_mul,mul_zero,sub_zero]
  · change ∀ i < k, C.diff f (C.rot i l) = 0 at he
    change C.norm (w*f) l = _

    have hz : C.weighted w (C.diff f) l = 0 := by
      refine Finset.sum_eq_zero fun i hi => mul_eq_zero_of_right _ ?_
      exact Finset.sum_eq_zero fun j hj => he j
        ((Finset.mem_range.mp hj).trans (Finset.mem_range.mp hi))
    rw [C.weighted_diff,hw,one_mul] at hz
    exact (sub_eq_zero.mp hz).symm

theorem isometry_iterate (i : ℕ) : Isometry (C.T^[i]) := by
  induction i with
  | zero => exact isometry_id
  | succ i ih =>
    rw [iterate_succ]
    exact ih.comp C.isom

theorem near_shift (hA : MapsTo C.T A A) (h : NearEq A n f g) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ T ⊆ A, (∀ x ∈ T, ∀ y ∈ T, dist x y < ε) →
      ∀ l, Lies l T → l.length = n → ∀ i, f (C.rot i l) = g (C.rot i l) := by
  obtain ⟨ε,hε,h⟩ := h
  refine ⟨ε,hε,fun T ht hd l hl hn i => h (C.T^[i] '' T) ?_ ?_
    _ (hl.map (mapsTo_image _ _)) (by simp [rot,hn])⟩
  · exact image_subset_iff.mpr fun _ hx => (hA.iterate i) (ht hx)
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact (C.isometry_iterate i).dist_eq _ _ |>.trans_lt (hd x hx y hy)

theorem near_op (hA : MapsTo C.T A A) (h : NearEq A n f g) (b : Bool) :
    NearEq A n (C.op b f) (C.op b g) := by
  obtain ⟨ε,hε,he⟩ := C.near_shift hA h
  refine ⟨ε,hε,fun T ht hd l hl hn => ?_⟩
  have h₀ := he T ht hd l hl hn 0
  rw [C.rot_zero] at h₀
  cases b
  · exact congrArg₂ (· - ·) h₀ (he T ht hd l hl hn 1)
  change C.partialSum f k l = C.partialSum g k l
  unfold partialSum
  exact Finset.sum_congr rfl (fun i _ => he T ht hd l hl hn i)

theorem near_solve (hA : MapsTo C.T A A) (hw : C.selector A w)
    {b : Bool} (he : NearEq A (n+1) (C.op (!b) f) 0) :
    NearEq A (n+1) (C.op b (C.solve w b f)) f := by
  obtain ⟨ε,hε,h⟩ := C.near_shift hA he
  obtain ⟨δ,hδ,hw⟩ := hw n
  refine ⟨min ε δ,lt_min hε hδ,fun T ht hd l hl hn => C.op_solve b w f l ?_ ?_⟩
  · exact hw T ht (fun x hx y hy => (lt_min_iff.mp (hd x hx y hy)).2) l hl hn
  exact fun i _ => h T ht (fun x hx y hy => (lt_min_iff.mp (hd x hx y hy)).1) l hl hn i

end Cycle

end KahlerRigidity.CoverCochain
