import KahlerRigidity.Conjugation

/-!
# Restriction along independent columns of a polynomial Jacobian

Suppose that, after clearing one denominator, the derivatives of P are
polynomial combinations of its derivatives in a fixed set of directions.
If P vanishes on a parallel coordinate plane where the denominator is not
identically zero, all its derivatives vanish there. This gives an injective
restriction on an entire family with the same differential relations.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open MvPolynomial

variable {σ τ : Type*}

private theorem commute_partial (i j : σ) (P : MvPolynomial σ ℂ) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  classical
  ext a
  simp only [coeff_pderiv, add_assoc]
  by_cases h : i = j
  · subst j
    rfl
  rw [add_comm (Finsupp.single i 1)]
  simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (Ne.symm h),
    add_zero]
  ring

private theorem partial_degree (i : σ) (P : MvPolynomial σ ℂ) :
    (pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
  rw [totalDegree, Finset.sup_le_iff]
  intro a ha
  have hc := mem_support_iff.mp ha
  rw [coeff_pderiv] at hc
  have h := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hc))
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)] at h
  exact Nat.le_sub_of_add_le h

/-- Restrict to a coordinate plane, keeping the coordinates indexed by e. -/
def slice (e : τ → σ) (a : σ → ℂ) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ :=
  aeval (Function.extend e X (fun i => C (a i)))

variable {e : τ → σ} {a : σ → ℂ}

theorem eval_slice (he : Function.Injective e) (a : σ → ℂ) (P : MvPolynomial σ ℂ) :
    eval (a ∘ e) (slice e a P) = eval a P := by
  have hh : (eval (a ∘ e)).comp (slice e a).toRingHom = eval a := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [slice]
    · intro i
      by_cases h : ∃ j, e j = i
      · obtain ⟨j,rfl⟩ := h
        simp [slice,he.extend_apply]
      · simp [slice,Function.extend_apply' _ _ _ h]
  exact DFunLike.congr_fun hh P

theorem slice_degree (he : Function.Injective e) (a : σ → ℂ) (P : MvPolynomial σ ℂ) :
    (slice e a P).totalDegree ≤ P.totalDegree := by
  let v := Function.extend e (X (R := ℂ)) (fun i => C (a i))
  have hv (i : σ) : (v i).totalDegree ≤ 1 := by
    by_cases h : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := h
      simp [v,he.extend_apply]
    · simp [v,Function.extend_apply' _ _ _ h]
  change (aeval v P).totalDegree ≤ _
  conv_lhs => rw [P.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro b hb
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree hb))
  exact Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (b i) (hv i))

private theorem slice_partial (he : Function.Injective e) (a : σ → ℂ) (j : τ)
    (P : MvPolynomial σ ℂ) :
    slice e a (pderiv (e j) P) = pderiv j (slice e a P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp [slice]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    have hx : slice e a (pderiv (e j) (X i)) = pderiv j (slice e a (X i)) := by
      by_cases h : ∃ l, e l = i
      · obtain ⟨l,rfl⟩ := h
        by_cases hlj : l = j
        · subst l
          simp [slice, he.extend_apply]
        · simp [slice, he.extend_apply, pderiv_X_of_ne hlj, pderiv_X_of_ne (he.ne hlj)]
      · have hne : i ≠ e j := fun hi => h ⟨j,hi.symm⟩
        simp [slice, Function.extend_apply' _ _ _ h, pderiv_X_of_ne hne]
    rw [pderiv_mul, map_add, map_mul, map_mul, hp, hx, map_mul, pderiv_mul]

section Jets

variable (ρ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ)

/-- All derivatives through order m vanish after restriction. -/
private def Vanish : ℕ → MvPolynomial σ ℂ → Prop
  | 0, P => ρ P = 0
  | m+1, P => ρ P = 0 ∧ ∀ i, Vanish m (pderiv i P)

variable {ρ} {m : ℕ} {P Q : MvPolynomial σ ℂ}

private lemma trace_zero (h : Vanish ρ m P) : ρ P = 0 := by
  cases m with
  | zero => exact h
  | succ m => exact h.1

private lemma lower (h : Vanish ρ (m+1) P) : Vanish ρ m P := by
  induction m generalizing P with
  | zero => exact h.1
  | succ m ih => exact ⟨h.1, fun i => ih (h.2 i)⟩

private lemma vanish_add (h : Vanish ρ m P) (g : Vanish ρ m Q) : Vanish ρ m (P+Q) := by
  induction m generalizing P Q with
  | zero => simp [Vanish, trace_zero h, trace_zero g]
  | succ m ih =>
    exact ⟨by rw [map_add,h.1,g.1,add_zero],fun i => by rw [map_add]; exact ih (h.2 i) (g.2 i)⟩

private lemma vanish_sub (h : Vanish ρ m P) (g : Vanish ρ m Q) : Vanish ρ m (P-Q) := by
  induction m generalizing P Q with
  | zero => simp [Vanish, trace_zero h, trace_zero g]
  | succ m ih =>
    exact ⟨by rw [map_sub,h.1,g.1,sub_zero],fun i => by rw [map_sub]; exact ih (h.2 i) (g.2 i)⟩

private lemma vanish_mul (Q : MvPolynomial σ ℂ) (h : Vanish ρ m P) : Vanish ρ m (Q*P) := by
  induction m generalizing Q P with
  | zero => simp [Vanish, trace_zero h]
  | succ m ih =>
    refine ⟨by rw [map_mul,h.1,mul_zero], fun i => ?_⟩
    rw [pderiv_mul]
    exact vanish_add (ih _ (lower h)) (ih _ (h.2 i))

private lemma cancel_factor (hQ : ρ Q ≠ 0) (h : Vanish ρ m (Q*P)) : Vanish ρ m P := by
  have h0 := trace_zero h
  rw [map_mul] at h0
  have hP := (mul_eq_zero.mp h0).resolve_left hQ
  induction m generalizing P with
  | zero => exact hP
  | succ m ih =>
    refine ⟨hP,fun i => ?_⟩
    have hh := h.2 i
    rw [pderiv_mul] at hh
    have h' := vanish_sub hh (vanish_mul (pderiv i Q) (ih (lower h) h0 hP))
    rw [add_sub_cancel_left] at h'
    have ht := trace_zero h'
    rw [map_mul] at ht
    exact ih h' ht ((mul_eq_zero.mp ht).resolve_left hQ)

private lemma tangent (he : Function.Injective e) (j : τ)
    (h : Vanish (slice e a) m P) : Vanish (slice e a) m (pderiv (e j) P) := by
  have h0 : slice e a (pderiv (e j) P) = 0 := by
    rw [slice_partial he, trace_zero h, map_zero]
  induction m generalizing P with
  | zero => exact h0
  | succ m ih =>
    refine ⟨h0,fun i => ?_⟩
    rw [commute_partial]
    exact ih (h.2 i) (by rw [slice_partial he, trace_zero (h.2 i), map_zero])

private lemma eq_zero_of_all_jets (h : ∀ m, Vanish ρ m P) : P = 0 := by
  induction P using WellFounded.induction
      (measure (fun P : MvPolynomial σ ℂ => P.totalDegree)).wf with
  | h P ih =>
  suffices hc : P = C (P.coeff 0) by
    have ht := trace_zero (h 0)
    have hC (c : ℂ) : ρ (C c) = C c := ρ.commutes c
    rw [hc, hC] at ht
    rw [hc, C_eq_zero, C_eq_zero.mp ht]
  by_cases hd : P.totalDegree = 0
  · exact totalDegree_eq_zero_iff_eq_C.mp hd
  rw [← vars_eq_empty_iff_eq_C]
  apply Finset.eq_empty_of_forall_notMem
  intro i
  apply notMem_vars_of_pderiv_zero (i := i)
  exact ih (pderiv i P) (show (pderiv i P).totalDegree < P.totalDegree from
    (partial_degree i P).trans_lt (by omega)) (fun m => (h (m+1)).2 i)

end Jets

/-- Uniqueness for a system of first-order equations on a coordinate plane. -/
theorem eq_zero_of_slice [Fintype τ] (he : Function.Injective e)
    {D P : MvPolynomial σ ℂ} (hD : eval a D ≠ 0)
    (h : ∀ i : σ, ∃ c : τ → MvPolynomial σ ℂ,
      D * pderiv i P = ∑ j, c j * pderiv (e j) P)
    (hP : slice e a P = 0) : P = 0 := by
  have hd : slice e a D ≠ 0 := fun h0 => hD (by rw [← eval_slice he a D,h0,map_zero])
  apply eq_zero_of_all_jets (ρ := slice e a)
  intro m
  induction m with
  | zero => exact hP
  | succ m ih =>
    refine ⟨hP, fun i => cancel_factor hd ?_⟩
    obtain ⟨c,hc⟩ := h i
    rw [hc]
    have hz : Vanish (slice e a) m 0 := by simpa using vanish_mul 0 ih
    exact Finset.sum_induction _ _ (fun _ _ => vanish_add) hz
      (fun j _ => vanish_mul (c j) (tangent he j ih))

end KahlerRigidity.CheegerColding
