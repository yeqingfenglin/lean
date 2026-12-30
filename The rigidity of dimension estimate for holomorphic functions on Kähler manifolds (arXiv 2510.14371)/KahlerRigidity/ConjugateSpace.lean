import KahlerRigidity.Conjugation
import KahlerRigidity.HarmonicDimension
import KahlerRigidity.MixedLimitPolynomial

/-!
# The conjugate space and the intersection estimate in Section 4.2

Here the variables in `s` are the real variables. The same proof handles
the real model and the mixed model. No assumption on a geometric limit
enters the linear algebra.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KahlerRigidity

open MvPolynomial Module
open scoped ComplexConjugate

variable {σ : Type*} {s : Finset σ} {d : ℕ}
local notation "Poly" => MvPolynomial σ ℂ

theorem conjugateCoeffs_involutive : Function.Involutive (conjugateCoeffs (σ := σ)) := by
  intro P
  have he : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id _ := by
    ext x
    simp
  rw [conjugateCoeffs,conjugateCoeffs,MvPolynomial.map_map,he,MvPolynomial.map_id]

/-- The coefficient involution acts conjugate-linearly even on the
mixed polynomial space. -/
def conjugateEquiv : Poly ≃ₛₗ[starRingEnd ℂ] Poly where
  toFun := conjugateCoeffs
  invFun := conjugateCoeffs
  left_inv := conjugateCoeffs_involutive
  right_inv := conjugateCoeffs_involutive
  map_add' _ _ := map_add _ _ _
  map_smul' c P := by simp [conjugateCoeffs,smul_eq_C_mul]

def conjugateSpace (V : Submodule ℂ Poly) : Submodule ℂ Poly :=
  V.map conjugateEquiv.toLinearMap

theorem mem_conjugateSpace {P : Poly} {V : Submodule ℂ Poly} :
    P ∈ conjugateSpace V ↔ conjugateCoeffs P ∈ V := by
  constructor
  · rintro ⟨Q,hQ,rfl⟩
    change conjugateCoeffs (conjugateCoeffs Q) ∈ V
    rw [conjugateCoeffs_involutive]
    exact hQ
  · intro hP
    exact ⟨_,hP,conjugateCoeffs_involutive P⟩

theorem finrank_conjugateSpace (V : Submodule ℂ Poly) :
    finrank ℂ (conjugateSpace V) = finrank ℂ V := by
  let e : V ≃ₛₗ[starRingEnd ℂ] conjugateSpace V := conjugateEquiv.submoduleMap V
  exact congrArg Cardinal.toNat
    (rank_eq_of_equiv_equiv (starRingEnd ℂ) e.toAddEquiv
      (starRingAut : RingAut ℂ).bijective e.map_smul').symm

theorem conjugateSpace_bounds {V : Submodule ℂ Poly} (hd : ∀ f ∈ V, f.totalDegree ≤ d)
    (hh : ∀ f ∈ V, lap s f = 0) :
    ∀ f ∈ conjugateSpace V, f.totalDegree ≤ d ∧ lap s f = 0 := by
  rintro _ ⟨f,hf,rfl⟩
  change (conjugateCoeffs f).totalDegree ≤ d ∧ lap s (conjugateCoeffs f) = 0
  constructor
  · simpa only [conjugateCoeffs,totalDegree,
      MvPolynomial.support_map_of_injective f (show Function.Injective (starRingEnd ℂ) from star_injective)] using hd f hf
  · simp only [conjugateCoeffs,lap,pderiv_map,← map_sum]
    rw [← lap,hh _ hf,map_zero]

variable [Fintype σ]

/-- Restrict to the complex coordinates. This map is injective on any
space already known to be independent of all the real variables. -/
theorem finrank_independent_of_real {U : Submodule ℂ Poly} (hd : ∀ f ∈ U, f.totalDegree ≤ d)
    (hi : ∀ f ∈ U, Disjoint s f.vars) :
    finrank ℂ U ≤ (Fintype.card σ - s.card + d).choose d := by
  classical
  let τ := {i : σ // i ∉ s}
  let r (i : σ) : MvPolynomial τ ℂ := if h : i ∉ s then X ⟨i,h⟩ else 0
  have hr : ∀ i, (r i).totalDegree ≤ 1 := by
    intro i
    unfold r
    split <;> simp
  let F : U →ₗ[ℂ] restrictTotalDegree τ ℂ d :=
    ((aeval r).toLinearMap.comp U.subtype).codRestrict _ fun P =>
      (mem_restrictTotalDegree _ _ _).mpr
        ((CheegerColding.MixedLimit.degree_linear_substitution r hr P.val).trans (hd _ P.property))
  have hinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    have hrp : aeval r P.val = 0 := congrArg Subtype.val hP
    have he : rename (@Subtype.val σ (fun i => i ∉ s)) (aeval r P.val) = P.val := by
      change (rename (@Subtype.val σ (fun i => i ∉ s))).toRingHom.comp
        (aeval r).toRingHom P.val = RingHom.id _ P.val
      refine hom_congr_vars ?_ ?_ rfl
      · ext1 x
        change rename (@Subtype.val σ (fun i => i ∉ s)) (aeval r (C x)) = C x
        rw [aeval_C,algebraMap_eq]
        exact rename_C _ x
      · intro i hip _
        have hni : i ∉ s := fun h => Finset.disjoint_left.mp (hi _ P.property) h hip
        change rename (@Subtype.val σ (fun i => i ∉ s)) (aeval r (X i)) = X i
        simp [r,hni]
    rw [hrp,map_zero] at he
    exact Subtype.ext he.symm
  have hcard : Fintype.card τ = Fintype.card σ - s.card := by
    simp [τ,Fintype.card_subtype_compl]
  rw [← hcard,← finrank_degree_le]
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- In degree at least two the codimension is the dimension of the
polynomials of degree at most `r`. We can distinguish any real axis. -/
theorem finrank_harmonic_add_le {U : Submodule ℂ Poly} {r : ℕ} (hs : s.Nonempty)
    (hd : ∀ f ∈ U, f.totalDegree ≤ r+2) (hh : ∀ f ∈ U, lap s f = 0) :
    finrank ℂ U + (Fintype.card σ + r).choose r ≤
      (Fintype.card σ + (r+2)).choose (r+2) := by
  classical
  obtain ⟨i,hi⟩ := hs
  let τ := {j : σ // j ≠ i}
  let e : σ ≃ Option τ := (Equiv.optionSubtypeNe i).symm
  let t := s.map e.toEmbedding
  have ht : none ∈ t := Finset.mem_map.mpr ⟨i,hi,e.eq_symm_apply.mp rfl⟩
  let F : U →ₗ[ℂ] restrictTotalDegree (Option τ) ℂ (r+2) :=
    ((rename e).toLinearMap.comp U.subtype).codRestrict _ fun P =>
      (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_rename_le e P.val).trans (hd _ P.property))
  have hinj : Function.Injective F := by
    intro P Q h
    exact Subtype.ext ((renameEquiv ℂ e).injective (congrArg Subtype.val h))
  have hk : ∀ P, F P ∈ LinearMap.ker (laplaceMap t r) := by
    intro P
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change lap t (rename e P.val) = 0
    have he : lap t (rename e P.val) = rename e (lap s P.val) := by
      rw [lap,lap,Finset.sum_map,map_sum]
      exact Finset.sum_congr rfl fun j _ => by
        change pderiv (e j) (pderiv (e j) _) = _
        rw [pderiv_rename e.injective,pderiv_rename e.injective]
    rw [he,hh _ P.property,map_zero]
  have hi' : Function.Injective (F.codRestrict _ hk) := fun _ _ h => hinj (congrArg Subtype.val h)
  have hu := LinearMap.finrank_le_finrank_of_injective hi'
  have hsum := (laplaceMap t r).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (laplace_surjective ht r),finrank_top,finrank_degree_le,
    finrank_degree_le,← Fintype.card_congr e] at hsum
  omega

omit [Fintype σ] in
theorem space_le_degree {U : Submodule ℂ Poly} (hd : ∀ f ∈ U, f.totalDegree ≤ d) :
    U ≤ restrictTotalDegree σ ℂ d :=
  fun f hf => (mem_restrictTotalDegree _ _ _).mpr (hd f hf)

/-- The binomial computation in Cases 1 and 2b, including degrees zero
and one. All variables contribute to the total degree. -/
theorem finrank_harmonic_twice {U : Submodule ℂ Poly} (hs : s.Nonempty)
    (hn : 2 ≤ Fintype.card σ)
    (hd : ∀ f ∈ U, f.totalDegree ≤ d) (hh : ∀ f ∈ U, lap s f = 0) :
    finrank ℂ U + (Fintype.card σ - 2 + d).choose d ≤
      2 * (Fintype.card σ - 1 + d).choose d := by
  have h := Submodule.finrank_mono (space_le_degree hd)
  rw [finrank_degree_le] at h
  match d with
  | 0 => simp only [Nat.choose_zero_right] at h ⊢; omega
  | 1 =>
    simp only [Nat.choose_one_right] at h ⊢
    omega
  | r+2 =>
    have he := finrank_harmonic_add_le hs hd hh
    let k := Fintype.card σ + r
    rw [show Fintype.card σ + (r+2) = k+1+1 by omega, Nat.choose_succ_succ,
      Nat.choose_succ_succ k r] at he
    rw [show Fintype.card σ - 2 + (r+2) = k by omega,
      show Fintype.card σ - 1 + (r+2) = k+1 by omega]
    have hpascal := Nat.choose_succ_succ k (r+1)
    change finrank ℂ U + k.choose r ≤
      k.choose r + k.choose (r+1) + (k+1).choose (r+2) at he
    change (k+1).choose (r+2) = k.choose (r+1) + k.choose (r+2) at hpascal
    omega

/-- Conjugation gives the sharp upper bound if the limit has at least
two real variables. The real model is the case `s = univ`. -/
theorem conjugate_dimension_bound {V : Submodule ℂ Poly} (hs : 2 ≤ s.card)
    (hd : ∀ f ∈ V, f.totalDegree ≤ d) (hh : ∀ f ∈ V, lap s f = 0)
    (hsq : ∀ f ∈ V, lap s (f^2) = 0) :
    finrank ℂ V ≤ (Fintype.card σ - 1 + d).choose d := by
  have h₁ := space_le_degree hd
  have h₂ := space_le_degree (fun f hf => (conjugateSpace_bounds hd hh f hf).1)
  let _ : FiniteDimensional ℂ V :=
    FiniteDimensional.of_injective (Submodule.inclusion h₁) (Submodule.inclusion_injective h₁)
  let _ : FiniteDimensional ℂ (conjugateSpace V) :=
    FiniteDimensional.of_injective (Submodule.inclusion h₂) (Submodule.inclusion_injective h₂)
  have hu := Submodule.finrank_sup_add_finrank_inf_eq V (conjugateSpace V)
  rw [finrank_conjugateSpace] at hu
  have hupp := finrank_harmonic_twice (Finset.card_pos.mp (show 0 < s.card by omega))
    (hs.trans (Finset.card_le_univ s)) (U := V ⊔ conjugateSpace V)
    (d := d) (fun _ hf => (mem_restrictTotalDegree _ _ _).mp (sup_le h₁ h₂ hf)) (by
      intro _ hfg
      obtain ⟨f,hf,g,hg,rfl⟩ := Submodule.mem_sup.mp hfg
      have ha : lap s (f+g) = lap s f + lap s g := by
        simp only [lap,map_add,Finset.sum_add_distrib]
      rw [ha,hh f hf,(conjugateSpace_bounds hd hh g hg).2,zero_add])
  have hint := finrank_independent_of_real (U := V ⊓ conjugateSpace V)
    (fun _ hf => hd _ hf.1) (fun _ hf => independent_real_vars hh hsq hf.1
      (mem_conjugateSpace.mp hf.2))
  have hbound := hint.trans (Nat.choose_le_choose d
    (show Fintype.card σ - s.card + d ≤ Fintype.card σ - 2 + d by omega))
  omega

/-- In one real variable the square identity directly kills its
derivative. For two or more, intersect with the conjugate space. -/
theorem section_four_bound {V : Submodule ℂ Poly} (hs : s.Nonempty)
    (hd : ∀ f ∈ V, f.totalDegree ≤ d) (hh : ∀ f ∈ V, lap s f = 0)
    (hsq : ∀ f ∈ V, lap s (f^2) = 0) :
    finrank ℂ V ≤ (Fintype.card σ - 1 + d).choose d := by
  by_cases h : 2 ≤ s.card
  · exact conjugate_dimension_bound h hd hh hsq
  have h1 : s.card = 1 := by have := Finset.card_pos.mpr hs; omega
  refine (finrank_independent_of_real (s := s) hd ?_).trans_eq (by rw [h1])
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h1
  intro f hf
  have hi := isotropic_gradient (hh _ hf) (hsq _ hf)
  rw [Finset.sum_singleton] at hi
  simpa using notMem_vars_of_pderiv_zero (eq_zero_of_pow_eq_zero hi)


end KahlerRigidity
