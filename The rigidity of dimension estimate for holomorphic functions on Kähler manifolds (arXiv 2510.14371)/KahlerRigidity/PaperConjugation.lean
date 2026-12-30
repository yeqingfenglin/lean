import KahlerRigidity.PaperAuxiliaryEuclidean
import KahlerRigidity.PaperCoefficientInduction

/-!
# The involution and the function spaces in Section 4

Here the inputs are actual functions, with the square hypothesis in degree
2d. The involution conjugates the argument in the complex factor before
conjugating the value. It agrees with conjugation of polynomial coefficients.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MvPolynomial
open scoped ComplexConjugate ContDiff Manifold

namespace KahlerRigidity.PaperMixed

open CheegerColding.MixedLimit InnerProductSpace

variable {p q d : ℕ}
local notation "V" => EuclideanSpace ℂ (Fin p)
local notation "Y" => EuclideanSpace ℝ (Fin q)
local notation "Q" => MvPolynomial (Fin p ⊕ Fin q) ℂ

/-- Evaluation is faithful on the entire polynomial algebra. -/
def onMixed (p q : ℕ) : MvPolynomial (Fin p ⊕ Fin q) ℂ →ₗ[ℂ]
    (EuclideanSpace ℂ (Fin p) → EuclideanSpace ℝ (Fin q) → ℂ) where
  toFun P z x := mixedEval z x P
  map_add' _ _ := funext fun _ => funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => funext fun _ => map_smul _ _ _

theorem onMixed_injective (p q : ℕ) : Function.Injective (onMixed p q) := by
  rw [injective_iff_map_eq_zero]
  intro P h
  exact zero_of_mixed_zero (fun z x => congrFun (congrFun h z) x)

theorem onMixed_square (P : Q) : onMixed p q (P ^ 2) = (onMixed p q P) ^ 2 := by
  funext z x
  exact map_pow (mixedEval z x) P 2

theorem onMixed_mem {P : Q} (hd : P.totalDegree ≤ d)
    (hh : lap (realVariables p q) P = 0) : onMixed p q P ∈ mixedSpace p q d :=
  (mem_mixedSpace _).mpr ⟨⟨P,hd,fun _ _ => rfl⟩,(harmonic_iff P).mpr hh⟩

/-- The operator T in the mixed case of Section 4.2. -/
def T (f : V → Y → ℂ) (z : V) (x : Y) : ℂ :=
  conj (f (WithLp.toLp 2 (fun i => conj (z i))) x)

theorem T_involutive : Function.Involutive (T (p:=p) (q:=q)) := by
  intro f
  funext z x
  simp [T]

theorem onMixed_conjugate (P : Q) :
    onMixed p q (conjugateCoeffs P) = T (onMixed p q P) := by
  funext z x
  let w : V := WithLp.toLp 2 (fun i => conj (z i))
  change mixedEval z x (conjugateCoeffs P) = conj (mixedEval w x P)
  have h : (starRingEnd ℂ) ∘ coords w x = coords z x := by
    funext i
    cases i <;> simp [coords,w]
  rw [eval_coords,eval_coords,conjugateCoeffs,eval_map,eval₂_comp,h]

/-- Independence gives a holomorphic function with the claimed metric growth. -/
theorem euclidean_of_independent {P : Q} (hd : P.totalDegree ≤ d)
    (hi : Disjoint (realVariables p q) P.vars) :
    ∃ g ∈ euclideanSpaceO (n:=p) 0 d, ∀ z x, onMixed p q P z x = g z := by
  let r : Fin p ⊕ Fin q → MvPolynomial (Fin p) ℂ := Sum.elim X (fun _ => 0)
  have hr (i) : (r i).totalDegree ≤ 1 := by cases i <;> simp [r]
  let G := aeval r P
  have hg : G.totalDegree ≤ d := (degree_linear_substitution r hr P).trans hd
  have he : rename (Sum.inl : Fin p → Fin p ⊕ Fin q) G = P := by
    change (rename (Sum.inl : Fin p → Fin p ⊕ Fin q)).toRingHom.comp
      (aeval r).toRingHom P = RingHom.id _ P
    refine hom_congr_vars ?_ ?_ rfl
    · ext1 a
      change rename (Sum.inl : Fin p → Fin p ⊕ Fin q) (aeval r (C a)) = C a
      rw [aeval_C,algebraMap_eq,rename_C]
    intro i hip _
    change rename (Sum.inl : Fin p → Fin p ⊕ Fin q) (aeval r (X i)) = X i
    cases i with
    | inl j => simp [r]
    | inr j =>
      exact False.elim (Finset.disjoint_left.mp hi
        (by simp [realVariables] : Sum.inr j ∈ realVariables p q) hip)
  refine ⟨fun z : V => eval z G,?_,fun z x => ?_⟩
  · let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin p => ℂ)
    refine mem_growthSpace.mpr ⟨mdifferentiable_iff_differentiable.mpr ?_,
      (growth_of_polynomial hg).comp_lipschitz e.lipschitz (map_zero e)⟩
    exact ((AnalyticOnNhd.eval_mvPolynomial G).contDiff
      (n:=1) |>.differentiable one_ne_zero).comp e.differentiable
  change mixedEval z x P = eval z G
  rw [eval_coords,← he,eval_rename]
  rfl

/-- Lemma 4.5 for a single fixed function. -/
theorem lemma_4_5 {f : V → Y → ℂ} (hf : f ∈ mixedSpace p q d)
    (hsq : f ^ 2 ∈ mixedSpace p q (2*d)) (hT : T f = f) :
    ∃ g ∈ euclideanSpaceO (n:=p) 0 d, ∀ z x, f z x = g z := by
  obtain ⟨⟨P,hd,he⟩,hh⟩ := (mem_mixedSpace _).mp hf
  have hp : f = onMixed p q P := funext fun z => funext (he z)
  subst f
  rw [← onMixed_square] at hsq
  have hc : conjugateCoeffs P = P :=
    onMixed_injective p q ((onMixed_conjugate P).trans hT)
  exact euclidean_of_independent hd (independent_by_coefficients
    ((harmonic_iff P).mp hh) ((harmonic_iff (P ^ 2)).mp ((mem_mixedSpace _).mp hsq).2) hc)

theorem T_add (f g : V → Y → ℂ) : T (f + g) = T f + T g := by
  funext z x
  simp [T]

theorem T_sub (f g : V → Y → ℂ) : T (f - g) = T f - T g := by
  funext z x
  simp [T]

theorem T_smul (a : ℂ) (f : V → Y → ℂ) : T (a • f) = conj a • T f := by
  funext z x
  simp [T]

/-- Split into the two fixed parts, as in the application of Lemma 4.5.
Both parts belong to the original subspace. -/
theorem intersection_euclidean {U : Submodule ℂ (V → Y → ℂ)}
    (h : U ≤ mixedSpace p q d) (hsq : ∀ f ∈ U, f ^ 2 ∈ mixedSpace p q (2*d))
    {f} (hf : f ∈ U) (ht : T f ∈ U) :
    ∃ g ∈ euclideanSpaceO (n:=p) 0 d, ∀ z x, f z x = g z := by
  have ha := U.add_mem hf ht
  have hb := U.smul_mem Complex.I (U.sub_mem hf ht)
  obtain ⟨a,ha',ea⟩ := lemma_4_5 (h ha) (hsq _ ha) (by
    rw [T_add,T_involutive,add_comm])
  obtain ⟨b,hb',eb⟩ := lemma_4_5 (h hb) (hsq _ hb) (by
    rw [T_smul,T_sub,T_involutive,Complex.conj_I,neg_smul,← smul_neg,neg_sub])
  let W := euclideanSpaceO (n:=p) 0 d
  refine ⟨_,W.smul_mem (2:ℂ)⁻¹ (W.sub_mem ha' (W.smul_mem Complex.I hb')),fun z x => ?_⟩
  change f z x = (2:ℂ)⁻¹ * (a z - Complex.I * b z)
  rw [← ea z x,← eb z x]
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
    ← mul_assoc,Complex.I_mul_I]
  ring

/-- Lemma 4.4. On the purely real space the two fixed parts are
twice the real part and minus twice the imaginary part. -/
theorem lemma_4_4 {U : Submodule ℂ (Y → ℂ)} (h : U ≤ harmonicSpace q d)
    (hsq : ∀ f ∈ U, f ^ 2 ∈ harmonicSpace q (2*d))
    {f} (hf : f ∈ U) (ht : (fun x => conj (f x)) ∈ U) :
    ∃ c : ℂ, ∀ x, f x = c := by
  let W := U.comap (LinearMap.proj (R:=ℂ)
    (φ:=fun _ : EuclideanSpace ℂ (Fin 0) => Y → ℂ) 0)
  have aux {F : EuclideanSpace ℂ (Fin 0) → Y → ℂ} {b : ℕ}
      (hm : F 0 ∈ harmonicSpace q b) : F ∈ mixedSpace 0 q b := by
    obtain ⟨G,hG⟩ := hm
    have he : G.val = F := by
      funext z
      rw [Subsingleton.elim z 0]
      exact hG
    exact he ▸ G.property
  have hw : W ≤ mixedSpace 0 q d := fun _ hg => aux (h hg)
  have hw' : ∀ F ∈ W, F ^ 2 ∈ mixedSpace 0 q (2*d) := fun _ hg => aux (hsq _ hg)
  let F := fun _ : EuclideanSpace ℂ (Fin 0) => f
  obtain ⟨g,_,he⟩ := intersection_euclidean hw hw' (f:=F) hf ht
  exact ⟨g 0,he 0⟩

end KahlerRigidity.PaperMixed
