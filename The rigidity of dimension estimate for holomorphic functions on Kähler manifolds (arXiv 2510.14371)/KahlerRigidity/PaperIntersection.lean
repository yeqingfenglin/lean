import KahlerRigidity.PaperConjugation
import KahlerRigidity.PaperLiuThreshold

/-!
# The dimension of the intersection in Section 4.2

Work directly with subspaces of the harmonic and mixed function spaces.
The two semilinear involutions preserve dimensions. Restriction to the
complex plane is injective on the intersection, by Lemma 4.5. In the
purely real case, Lemma 4.4 reduces the restriction to one value.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MvPolynomial Module
open scoped ComplexConjugate

namespace KahlerRigidity.PaperMixed

open CheegerColding.MixedLimit

variable {p q d : ℕ}
local notation "V" => EuclideanSpace ℂ (Fin p)
local notation "Y" => EuclideanSpace ℝ (Fin q)
local notation "Q" => MvPolynomial (Fin p ⊕ Fin q) ℂ

theorem mixed_finite (p q d : ℕ) : FiniteDimensional ℂ (mixedSpace p q d) := by
  unfold mixedSpace
  infer_instance

theorem harmonic_finite (q d : ℕ) : FiniteDimensional ℂ (harmonicSpace q d) := by
  let _ := mixed_finite 0 q d
  unfold harmonicSpace
  infer_instance

section
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The number of dimensions forced into the intersection by the
dimension of the ambient space. -/
theorem intersection_inequality {U A : Submodule ℂ E} [FiniteDimensional ℂ A]
    (S : E ≃ₛₗ[starRingEnd ℂ] E) (hS : Function.Involutive S)
    (hs : ∀ f ∈ A, S f ∈ A) (h : U ≤ A)
    {r : ℕ} (hb : ∀ W : Submodule ℂ E, (∀ f ∈ W, f ∈ U ∧ S f ∈ U) → finrank ℂ W ≤ r) :
    2 * finrank ℂ U ≤ finrank ℂ A + r := by
  let U' := U.map S.toLinearMap
  have h' : U' ≤ A := by
    rintro _ ⟨f,hf,rfl⟩
    exact hs f (h hf)
  let _ := Submodule.finiteDimensional_of_le h
  let _ := Submodule.finiteDimensional_of_le h'
  have e : U ≃ₛₗ[starRingEnd ℂ] U' := S.submoduleMap U
  have hr : finrank ℂ U' = finrank ℂ U :=
    congrArg Cardinal.toNat
      (rank_eq_of_equiv_equiv (starRingEnd ℂ) e.toAddEquiv
        (starRingAut : RingAut ℂ).bijective e.map_smul').symm
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U U'
  have hu : finrank ℂ (U ⊔ U' : Submodule ℂ E) ≤ finrank ℂ A :=
    Submodule.finrank_mono (sup_le h h')
  have hi : finrank ℂ (U ⊓ U' : Submodule ℂ E) ≤ r := by
    apply hb
    rintro f ⟨hf,g,hg,hgf⟩
    change S g = f at hgf
    exact ⟨hf,by rw [← hgf,hS]; exact hg⟩
  omega

end

def mixedConjugation : (V → Y → ℂ) ≃ₛₗ[starRingEnd ℂ] (V → Y → ℂ) where
  toFun := T
  invFun := T
  left_inv := T_involutive
  right_inv := T_involutive
  map_add' := T_add
  map_smul' := T_smul

def realConjugation : (Y → ℂ) ≃ₛₗ[starRingEnd ℂ] (Y → ℂ) where
  toFun f x := conj (f x)
  invFun f x := conj (f x)
  left_inv f := by funext x; simp
  right_inv f := by funext x; simp
  map_add' f g := by funext x; simp
  map_smul' a f := by funext x; simp

theorem T_mem {f : V → Y → ℂ} (hf : f ∈ mixedSpace p q d) :
    T f ∈ mixedSpace p q d := by
  obtain ⟨⟨P,hd,he⟩,hh⟩ := (mem_mixedSpace _).mp hf
  have hp : f = onMixed p q P := funext fun z => funext (he z)
  subst f
  rw [← onMixed_conjugate]
  apply onMixed_mem
  · simpa only [conjugateCoeffs,totalDegree,
      MvPolynomial.support_map_of_injective P
        (show Function.Injective (starRingEnd ℂ) from star_injective)] using hd
  · simp only [conjugateCoeffs,lap,pderiv_map,← map_sum]
    rw [← lap,(harmonic_iff P).mp hh,map_zero]

theorem conj_mem {f : Y → ℂ} (hf : f ∈ harmonicSpace q d) :
    (fun x => conj (f x)) ∈ harmonicSpace q d := by
  obtain ⟨F,rfl⟩ := hf
  refine ⟨⟨T F.val,T_mem F.property⟩,?_⟩
  funext x
  change T F.val 0 x = conj (F.val 0 x)
  unfold T
  rw [Subsingleton.elim (WithLp.toLp 2 _) (0 : EuclideanSpace ℂ (Fin 0))]

/-- Restriction to the zero real tuple is injective for functions
independent of the real variables. -/
theorem finrank_restriction {W : Submodule ℂ (V → Y → ℂ)}
    (h : ∀ f ∈ W, ∃ g ∈ euclideanSpaceO (n:=p) 0 d, ∀ z x, f z x = g z) :
    finrank ℂ W ≤ (p+d).choose d := by
  have hr (f : W) : (fun z => f.val z 0) ∈ euclideanSpaceO (n:=p) 0 d := by
    obtain ⟨g,hg,he⟩ := h _ f.property
    exact (show (fun z => f.val z 0) = g from funext fun z => he z 0).symm ▸ hg
  let L : W →ₗ[ℂ] euclideanSpaceO (n:=p) 0 d :=
    { toFun := fun f => ⟨_,hr f⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    obtain ⟨g,_,he⟩ := h _ f.property
    apply Subtype.ext
    funext z x
    rw [he,← he z 0]
    exact congrFun (congrArg Subtype.val hf) z
  have hp : 0 < finrank ℂ (euclideanSpaceO (n:=p) 0 d) := by
    rw [euclideanSpaceO_dimension]
    exact Nat.choose_pos (by omega)
  let _ := Module.finite_of_finrank_pos hp
  exact (LinearMap.finrank_le_finrank_of_injective hi).trans_eq (euclideanSpaceO_dimension _ _)

theorem real_intersection_bound {U : Submodule ℂ (Y → ℂ)}
    (h : U ≤ harmonicSpace q d) (hsq : ∀ f ∈ U, f ^ 2 ∈ harmonicSpace q (2*d)) :
    2 * finrank ℂ U ≤ finrank ℂ (harmonicSpace q d) + 1 := by
  let _ := harmonic_finite q d
  refine intersection_inequality realConjugation (fun f => by ext x; simp [realConjugation])
    (fun _ hf => conj_mem hf) h ?_
  intro W hw
  let L : W →ₗ[ℂ] ℂ :=
    { toFun f := f.val 0
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have ha := hw _ f.property
    obtain ⟨c,he⟩ := lemma_4_4 h hsq ha.1 ha.2
    apply Subtype.ext
    funext x
    rw [he,← he 0]
    exact hf
  simpa using LinearMap.finrank_le_finrank_of_injective hi

theorem mixed_intersection_bound {U : Submodule ℂ (V → Y → ℂ)}
    (h : U ≤ mixedSpace p q d) (hsq : ∀ f ∈ U, f ^ 2 ∈ mixedSpace p q (2*d)) :
    2 * finrank ℂ U ≤ finrank ℂ (mixedSpace p q d) + (p+d).choose d := by
  let _ := mixed_finite p q d
  refine intersection_inequality mixedConjugation T_involutive (fun _ hf => T_mem hf) h ?_
  intro W hw
  exact finrank_restriction fun f hf => intersection_euclidean h hsq (hw f hf).1 (hw f hf).2

/-- Case 2a. With a single real axis the square identity gives the
vanishing of that partial derivative with no conjugation required. -/
theorem one_real_axis_bound {U : Submodule ℂ (V → Y → ℂ)}
    (hq : q = 1) (h : U ≤ mixedSpace p q d)
    (hsq : ∀ f ∈ U, f ^ 2 ∈ mixedSpace p q (2*d)) :
    finrank ℂ U ≤ (p+d).choose d := by
  apply finrank_restriction
  intro f hf
  obtain ⟨⟨P,hd,he⟩,hh⟩ := (mem_mixedSpace _).mp (h hf)
  have hp : f = onMixed p q P := funext fun z => funext (he z)
  have hs := hsq f hf
  subst f
  rw [← onMixed_square] at hs
  apply euclidean_of_independent hd
  have hi := isotropic_gradient ((harmonic_iff P).mp hh)
    ((harmonic_iff (P ^ 2)).mp ((mem_mixedSpace _).mp hs).2)
  obtain ⟨i,heq⟩ := Finset.card_eq_one.mp
    ((card_realVariables (a:=p) (b:=q)).trans hq)
  rw [heq,Finset.sum_singleton] at hi
  rw [heq]
  simpa using notMem_vars_of_pderiv_zero (eq_zero_of_pow_eq_zero hi)

/-- The dimension computation in Cases 1 and 2b. -/
theorem binomial_balance {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    ((n+d).choose n - (n+d-2).choose n) + (n-2+d).choose d =
      2 * (n-1+d).choose d := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show r+2-2=r by omega,show r+2-1=r+1 by omega,
    ← Nat.choose_symm_add,← Nat.choose_symm_add (a:=r+1),
    show r+2+d=r+d+2 by omega,show r+d+2-2=r+d by omega,
    show r+1+d=r+d+1 by omega]
  rw [show r+2=r+1+1 by omega,show r+d+2=r+d+1+1 by omega]
  have h₁ := Nat.choose_succ_succ' (r+d+1) (r+1)
  have h₂ := Nat.choose_succ_succ' (r+d) (r+1)
  have h₃ := Nat.choose_succ_succ' (r+d) r
  omega

/-- Case 1, including the zero-dimensional and one-dimensional models. -/
theorem real_space_bound {U : Submodule ℂ (Y → ℂ)}
    (h : U ≤ harmonicSpace q d) (hsq : ∀ f ∈ U, f ^ 2 ∈ harmonicSpace q (2*d)) :
    finrank ℂ U ≤ (q-1+d).choose d := by
  have hi := real_intersection_bound h hsq
  rcases Nat.eq_zero_or_pos q with rfl|hq
  · rw [harmonic_dimension_zero] at hi
    simp
    omega
  rw [remark_2_10 hq] at hi
  by_cases h₂ : 2 ≤ q
  · have := binomial_balance h₂ d
    have := Nat.choose_pos (by omega : d ≤ q-2+d)
    omega
  have he : q = 1 := by omega
  subst q
  simp only [Nat.choose_one_right] at hi
  simp
  omega

/-- Cases 2a and 2b, with no restriction on the order d. -/
theorem mixed_space_bound {U : Submodule ℂ (V → Y → ℂ)}
    (hq : 0 < q) (h : U ≤ mixedSpace p q d)
    (hsq : ∀ f ∈ U, f ^ 2 ∈ mixedSpace p q (2*d)) :
    finrank ℂ U ≤ (p+q-1+d).choose d := by
  by_cases h₁ : q = 1
  · rw [show p+q-1=p by omega]
    exact one_real_axis_bound h₁ h hsq
  have hi := mixed_intersection_bound h hsq
  rw [lemma_2_9 p hq] at hi
  have ha := binomial_balance (by omega : 2 ≤ p+q) d
  have hb := Nat.choose_le_choose d (by omega : p+d ≤ p+q-2+d)
  omega

end KahlerRigidity.PaperMixed
