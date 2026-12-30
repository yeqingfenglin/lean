import KahlerRigidity.UniformCoverAlternating
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Order.Compact

/-!
# Selecting one translate by rounded labels

Round points to nearby members of a net. On a sufficiently small tuple
the different translates occupy disjoint sets of labels. Choosing a
single label in their union selects exactly one translate. Recording
the labels of all translates makes this construction equivariant.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Set Filter Metric Function
open scoped Topology

namespace KahlerRigidity.CoverCochain.Cycle

variable {X : Type*} [MetricSpace X] {k : ℕ} (C : Cycle X k)
    {A : Set X}

theorem pos (C : Cycle X k) : 0 < k := Nat.zero_lt_of_lt C.large

theorem periodic (x : X) : IsPeriodicPt C.T k x := congrFun C.period x

def labels (r : X → X) (x : X) (i : Fin k) := r (C.T^[i.val] x)

theorem labels_eq {r : X → X} {x y : X} (h : C.labels r x = C.labels r y) (n : ℕ) :
    r (C.T^[n] x) = r (C.T^[n] y) := by
  rw [← (C.periodic x).iterate_mod_apply n,← (C.periodic y).iterate_mod_apply n]
  exact congrFun h ⟨n % k,Nat.mod_lt _ C.pos⟩

theorem labels_shift {r : X → X} (i : ℕ) (x y : X) (h : C.labels r x = C.labels r y) :
    C.labels r (C.T^[i] x) = C.labels r (C.T^[i] y) := by
  funext j
  unfold labels
  rw [← iterate_add_apply,← iterate_add_apply]
  exact C.labels_eq h _

def seen (r : X → X) (l : List X) : Set X := {y | ∃ x ∈ l, r x = y}

def orbitSet (r : X → X) (l : List X) : Set X :=
  {y | ∃ i : Fin k, ∃ x ∈ l, C.labels r x i = y}

theorem orbit_mem {r : X → X} {l : List X} {y : X} :
    y ∈ C.orbitSet r l ↔ ∃ i : ℕ, ∃ x ∈ l, r (C.T^[i] x) = y := by
  constructor
  · rintro ⟨i,x,hx,h⟩
    exact ⟨i.val,x,hx,h⟩
  rintro ⟨i,x,hx,h⟩
  exact ⟨⟨i%k,Nat.mod_lt _ C.pos⟩,x,hx,
    (congrArg r ((C.periodic x).iterate_mod_apply i)).trans h⟩

theorem orbit_rot (r : X → X) (l : List X) (n : ℕ) :
    C.orbitSet r (C.rot n l) = C.orbitSet r l := by
  ext y
  rw [C.orbit_mem,C.orbit_mem]
  constructor
  · rintro ⟨i,z,hz,h⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact ⟨i+n,x,hx,by rwa [iterate_add_apply]⟩
  rintro ⟨i,x,hx,h⟩
  have ht : C.T^[n*k] = id := by rw [Nat.mul_comm,iterate_mul,C.period]; simp
  refine ⟨i+n*k-n,C.T^[n] x,List.mem_map_of_mem hx,?_⟩
  have hle : n ≤ n*k := Nat.le_mul_of_pos_right n C.pos
  rw [← iterate_add_apply,Nat.sub_add_cancel (by omega),iterate_add_apply,ht,id_eq]
  exact h

open Classical in
def chooseWeight (S T : Set X) : ZMod k :=
  if h : S.Nonempty then if h.choose ∈ T then 1 else 0 else 0

def weight (r : X → X) (l : List X) : ZMod k :=
  chooseWeight (C.orbitSet r l) (seen r l)

theorem symmetric_weight (r : X → X) : Symmetric (C.labels r) (C.weight r) := by
  constructor
  · intro l x y t h
    have hr : r x = r y := C.labels_eq h 0
    unfold weight
    congr 1
    · ext z
      simp [orbitSet,or_and_right,exists_or,h]
    ext z
    simp [seen,or_and_right,exists_or,hr]
  intro l x y t
  unfold weight
  congr 1 <;> ext z <;>
    simp [orbitSet,seen,or_and_right,exists_or,or_left_comm]

theorem distinct {i j : ℕ} (hi : i < k) (hj : j < k) (h : i ≠ j) (x : X) :
    C.T^[i] x ≠ C.T^[j] x := by
  wlog hlt : i < j generalizing i j
  · exact (this hj hi h.symm (by omega)).symm
  have he : C.T^[j] x = C.T^[j-i] (C.T^[i] x) := by
    rw [← iterate_add_apply,Nat.sub_add_cancel hlt.le]
  exact (he.trans_ne (C.free (j-i) (by omega) (by omega) (C.T^[i] x))).symm

theorem displacement (C : Cycle X k) (hA : IsCompact A) :
    ∃ ε > (0:ℝ), ∀ i j : Fin k, i ≠ j → ∀ x ∈ A,
      ε ≤ dist (C.T^[i.val] x) (C.T^[j.val] x) := by
  have h (i j : Fin k) : ∀ᶠ ε in 𝓝[>] (0:ℝ), i ≠ j → ∀ x ∈ A,
      ε ≤ dist (C.T^[i.val] x) (C.T^[j.val] x) := by
    by_cases he : i = j
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    rcases A.eq_empty_or_nonempty with rfl|hn
    · simp
    obtain ⟨x,hx,hmin⟩ := hA.exists_isMinOn hn
      (((C.isometry_iterate i.val).continuous.dist
        (C.isometry_iterate j.val).continuous).continuousOn)
    have hp := dist_pos.mpr (C.distinct i.isLt j.isLt (fun h => he (Fin.ext h)) x)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with ε hε hn y hy
    exact (le_of_lt hε).trans (hmin hy)
  exact (eventually_mem_nhdsWithin.and (eventually_all.mpr
    (fun i => eventually_all.mpr (h i)))).exists

theorem selector_of_rounding {r : X → X} {ε : ℝ} (hε : 0 < ε) (hm : MapsTo C.T A A)
    (hd : ∀ i j : Fin k, i ≠ j → ∀ x ∈ A, 4*ε ≤ dist (C.T^[i.val] x) (C.T^[j.val] x))
    (hr : ∀ x ∈ A, dist x (r x) ≤ ε) : C.selector A (C.weight r) := by
  classical
  intro n
  refine ⟨ε,hε,fun S hs hS l hl hn => ?_⟩
  have hne : (C.orbitSet r l).Nonempty := by
    obtain ⟨x,t,rfl⟩ := List.exists_cons_of_ne_nil (show l ≠ [] by
      intro he; simp [he] at hn)
    exact ⟨_,⟨0,C.pos⟩,x,List.mem_cons_self ..,rfl⟩
  obtain ⟨i,x,hx,hxi⟩ := hne.choose_spec
  have h₁ : hne.choose ∈ seen r (C.rot i.val l) :=
    ⟨_,List.mem_map_of_mem hx,hxi⟩
  have h₂ (j : Fin k) (hj : j ≠ i) : hne.choose ∉ seen r (C.rot j.val l) := by
    rintro ⟨y,hy,he⟩
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    have h₀ : r (C.T^[i.val] x) = r (C.T^[j.val] z) := hxi.trans he.symm
    have h₃ := hd i j hj.symm x (hs (hl _ hx))
    have h₄ := hr _ ((hm.iterate i.val) (hs (hl _ hx)))
    have h₅ := hr _ ((hm.iterate j.val) (hs (hl _ hz)))
    have h₆ := (C.isometry_iterate j.val).dist_eq z x |>.trans_lt (hS z (hl _ hz) x (hl _ hx))
    have h₇ := dist_triangle (C.T^[i.val] x) (C.T^[j.val] z) (C.T^[j.val] x)
    have h₈ := dist_triangle_right (C.T^[i.val] x) (C.T^[j.val] z) (r (C.T^[i.val] x))
    rw [h₀] at h₈ h₄
    linarith
  change ∑ j ∈ Finset.range k, C.weight r (C.rot j l) = 1
  rw [Finset.sum_eq_single_of_mem i.val (Finset.mem_range.mpr i.isLt)]
  · rw [weight,C.orbit_rot,chooseWeight,dif_pos hne,if_pos h₁]
  intro j hj hji
  have hh := h₂ ⟨j,Finset.mem_range.mp hj⟩ (fun h => hji (congrArg Fin.val h))
  rw [weight,C.orbit_rot,chooseWeight,dif_pos hne,if_neg hh]

/-- Uniformly bounded local multiplicity of arbitrarily fine roundings
precludes a free finite cyclic action on a contractible space. -/
theorem no_free_cycle [ContractibleSpace X] (C : Cycle X k) (N : ℕ)
    (hr : ∀ A : Set X, IsCompact A → ∀ ε : ℝ, 0 < ε →
      ∃ r : X → X, (∀ x ∈ A, dist x (r x) ≤ ε) ∧
        ∀ T ⊆ A, (∀ x ∈ T, ∀ y ∈ T, dist x y < ε) →
          ∃ S : Finset X, S.card ≤ N ∧ ∀ x ∈ T, r x ∈ S) : False := by
  classical
  obtain ⟨A,hA,hm,h⟩ := C.no_selector (Fin k → X) (N^k)
  obtain ⟨δ,hδ,hd⟩ := C.displacement hA
  let ε := δ/4
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨r,he,hcount⟩ := hr A hA ε hε
  have hw := C.selector_of_rounding hε hm
    (fun i j hij x hx => by rw [show 4*ε = δ by unfold ε; ring]; exact hd i j hij x hx) he
  apply h _ _ hw (C.symmetric_weight r) C.labels_shift ε hε
  intro T ht ht'
  have hex (i : Fin k) : ∃ S : Finset X, S.card ≤ N ∧ ∀ x ∈ T, C.labels r x i ∈ S := by
    have hsub : C.T^[i.val] '' T ⊆ A :=
      image_subset_iff.mpr fun x hx => hm.iterate i.val (ht hx)
    have hs (x : X) (hx : x ∈ C.T^[i.val] '' T) (y : X) (hy : y ∈ C.T^[i.val] '' T) :
        dist x y < ε := by
      obtain ⟨x,hx,rfl⟩ := hx
      obtain ⟨y,hy,rfl⟩ := hy
      exact ((C.isometry_iterate i.val).dist_eq x y).trans_lt (ht' x hx y hy)
    obtain ⟨S,hS,hmem⟩ := hcount _ hsub hs
    exact ⟨S,hS,fun x hx => hmem _ (mem_image_of_mem _ hx)⟩
  choose S hS hmem using hex
  refine ⟨Fintype.piFinset S,?_,fun x hx => Fintype.mem_piFinset.mpr fun i => hmem i x hx⟩
  rw [Fintype.card_piFinset]
  exact (Finset.prod_le_prod' (g:=fun _ => N) (fun i _ => hS i)).trans_eq (by simp)

end KahlerRigidity.CoverCochain.Cycle
