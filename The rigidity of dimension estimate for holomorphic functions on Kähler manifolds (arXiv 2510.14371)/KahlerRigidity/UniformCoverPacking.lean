import KahlerRigidity.UniformCoverLabels
import KahlerRigidity.CheegerColding.Packing

/-!
# Finite-order isometries on a contractible doubling space

Bishop–Gromov comparison bounds how many nearest net points can occur
in any set of diameter smaller than the mesh. The cyclic obstruction
then excludes a nontrivial action whose nonidentity powers are free.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Filter Metric Function MeasureTheory
open scoped Topology

namespace KahlerRigidity.CoverCochain

open CheegerColding

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {n : ℕ}

theorem bounded_rounding [Nonempty X] (bg : ∀ x, BishopGromov μ n x)
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤) (hpos : ∀ x r, 0 < r → 0 < μ (ball x r))
    (A : Set X) (hA : IsCompact A) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : X → X, (∀ x ∈ A, dist x (r x) ≤ ε) ∧
      ∀ T ⊆ A, (∀ x ∈ T, ∀ y ∈ T, dist x y < ε) →
        ∃ S : Finset X, S.card ≤ 12^(2*n) ∧ ∀ x ∈ T, r x ∈ S := by
  classical
  obtain ⟨p⟩ := (inferInstance : Nonempty X)
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall p).mp hA.isBounded
  let sep := fun S : Finset X => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ε ≤ dist x y
  have hpacking (S : Finset X) (hS : sep S) (z : X) {r : ℝ}
      (hr : ε/2 ≤ r) (hz : ∀ x ∈ S, dist x z ≤ r) :
      (S.card : ℝ) ≤ (3*r / (ε/2))^(2*n) := by
    have h := packing_bound bg hf hpos z (fun i : ↥S => i.val) (half_pos hε) hr
      (fun i => hz i.val i.property) (fun i j hij => by
        rw [add_halves]
        exact hS _ i.property _ j.property (fun h => hij (Subtype.ext h)))
    simpa using h
  obtain ⟨S,hs,hc⟩ : ∃ S : Finset X, sep S ∧ ∀ x ∈ A, ∃ z ∈ S, dist x z ≤ ε := by
    by_contra h
    have hstep (N : ℕ) : ∃ S : Finset X, S.card = N ∧ sep S ∧ ∀ x ∈ S, x ∈ A := by
      induction N with
      | zero => exact ⟨∅,by simp [sep]⟩
      | succ N ih =>
        obtain ⟨S,hc,hs,ha⟩ := ih
        have hn : ¬∀ x ∈ A, ∃ z ∈ S, dist x z ≤ ε := fun he => h ⟨S,hs,he⟩
        push Not at hn
        obtain ⟨x,hx,h⟩ := hn
        have hnot : x ∉ S := fun he => (h x he).not_ge (by simp [hε.le])
        refine ⟨insert x S,by rw [Finset.card_insert_of_notMem hnot,hc],?_,?_⟩
        · intro y hy z hz he
          rcases Finset.mem_insert.mp hy with rfl|hy' <;> rcases Finset.mem_insert.mp hz with rfl|hz'
          · exact (he rfl).elim
          · exact (h _ hz').le
          · rw [dist_comm]; exact (h _ hy').le
          exact hs _ hy' _ hz' he
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl|hy
        · exact hx
        exact ha y hy
    obtain ⟨N,hN⟩ := exists_nat_gt ((3 * max R (ε/2) / (ε/2))^(2*n))
    obtain ⟨S,hc,hs,ha⟩ := hstep N
    have h := hpacking S hs p (le_max_right R (ε/2))
      (fun x hx => (mem_closedBall.mp (hR (ha x hx))).trans (le_max_left _ _))
    exact hN.not_ge (hc ▸ h)
  choose! r hr hr' using hc
  refine ⟨r,hr',fun T ht hd => ?_⟩
  rcases T.eq_empty_or_nonempty with rfl|hne
  · exact ⟨∅,by simp⟩
  obtain ⟨z,hz⟩ := hne
  let U := S.filter fun x => dist x z ≤ 2*ε
  have hus : ∀ x ∈ U, x ∈ S := fun _ h => (Finset.mem_filter.mp h).1
  refine ⟨U,?_,fun x hx => Finset.mem_filter.mpr ⟨hr _ (ht hx),?_⟩⟩
  · have h := hpacking U (fun x hx y hy => hs x (hus x hx) y (hus y hy)) z
      (show ε/2 ≤ 2*ε by linarith) (fun _ h => (Finset.mem_filter.mp h).2)
    rw [show 3*(2*ε)/(ε/2) = (12:ℝ) by field_simp; ring] at h
    exact_mod_cast h
  exact (dist_triangle _ x _).trans (by rw [dist_comm (r x)];linarith [hr' x (ht hx),hd x hx z hz])

/-- Every isometry of finite orbit type in which agreement at one
point forces agreement everywhere is trivial. -/
theorem trivial_isometry [ContractibleSpace X] (bg : ∀ x, BishopGromov μ n x)
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤) (hpos : ∀ x r, 0 < r → 0 < μ (ball x r))
    {T : X → X} (hT : Isometry T)
    (hfinite : ∀ x, (range fun i : ℕ => T^[i] x).Finite)
    (hfix : ∀ i : ℕ, ∀ x, T^[i] x = x → T^[i] = id) : T = id := by
  classical
  by_contra h
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hex : ∃ i : ℕ, 0 < i ∧ T^[i] = id := by
    let _ := (hfinite x).to_subtype
    obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun i : ℕ => (⟨T^[i] x,mem_range_self i⟩ : range fun n => T^[n] x))
    have he : T^[i] x = T^[j] x := congrArg Subtype.val he
    rcases lt_or_gt_of_ne hij with hlt|hlt
    · exact ⟨j-i,by omega,hfix _ (T^[i] x)
        (by rw [← iterate_add_apply,Nat.sub_add_cancel hlt.le];exact he.symm)⟩
    exact ⟨i-j,by omega,hfix _ (T^[j] x)
      (by rw [← iterate_add_apply,Nat.sub_add_cancel hlt.le];exact he)⟩
  let k := Nat.find hex
  obtain ⟨hk,hk'⟩ := (show 0 < k ∧ T^[k] = id from Nat.find_spec hex)
  have h₁ : 1 < k := by
    by_contra hn
    rw [show k = 1 by omega,iterate_one] at hk'
    exact h hk'
  let C : Cycle X k := ⟨T,hT,hk',h₁,fun i hi hik y he =>
    hik.not_ge (Nat.find_min' hex ⟨hi,hfix i y he⟩)⟩
  exact C.no_free_cycle (12^(2*n)) (bounded_rounding bg hf hpos)

end KahlerRigidity.CoverCochain
