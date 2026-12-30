import KahlerRigidity.PaperAuxiliaryMaximum

/-!
# Exact dimensions of the mixed harmonic spaces

For q > 0 the map P ↦ Δₓ((1−|x|²)P) is an injective endomorphism
of the lower-degree space. Surjectivity of the mixed Laplacian follows.
We include the low degrees, and give the separate answer when there
are no real variables.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Metric Filter MvPolynomial
open scoped Topology ContDiff

namespace KahlerRigidity

namespace PaperMixed
open InnerProductSpace CheegerColding.MixedLimit
open scoped Laplacian

variable {p q d : ℕ}
local notation "V" => EuclideanSpace ℂ (Fin p)
local notation "Y" => EuclideanSpace ℝ (Fin q)
local notation "Q" => MvPolynomial (Fin p ⊕ Fin q) ℂ
local notation "e" => EuclideanSpace.basisFun (Fin q) ℝ


/-- Equation (2.2), by the endomorphism used in the paper. -/
theorem mixed_laplacian_surjective (p : ℕ) (hq : 0 < q) (r : ℕ) :
    Function.Surjective (laplaceMap (realVariables p q) r) := by
  let L : restrictTotalDegree (Fin p ⊕ Fin q) ℂ r →ₗ[ℂ]
      restrictTotalDegree (Fin p ⊕ Fin q) ℂ (r+2) :=
    { toFun := fun F => ⟨barrier p q * F.val, by
        apply (mem_restrictTotalDegree _ _ _).mpr
        refine (totalDegree_mul _ _).trans ?_
        rw [Nat.add_comm r 2]
        exact Nat.add_le_add (barrier_degree _ _) ((mem_restrictTotalDegree ..).mp F.property)⟩
      map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (mul_smul_comm _ _ _) }
  have hi : Function.Injective ((laplaceMap (realVariables p q) r).comp L) := by
    rw [injective_iff_map_eq_zero]
    intro F hF
    exact Subtype.ext (barrier_injective hq F.val (congrArg Subtype.val hF))
  intro F
  obtain ⟨G,hG⟩ := LinearMap.surjective_of_injective hi F
  exact ⟨L G,hG⟩

/-- Bounded-degree polynomials with harmonic real slices. -/
def coefficients (p q d : ℕ) : Submodule ℂ (restrictTotalDegree (Fin p ⊕ Fin q) ℂ d) where
  carrier := {F | lap (realVariables p q) F.val = 0}
  zero_mem' := by simp [lap]
  add_mem' := by
    intro F G hF hG
    change lap (realVariables p q) F.val = 0 at hF
    change lap (realVariables p q) G.val = 0 at hG
    change lap (realVariables p q) (F.val + G.val) = 0
    simp only [lap,map_add,Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) hF hG).trans (add_zero _)
  smul_mem' := by
    intro c F hF
    change lap (realVariables p q) F.val = 0 at hF
    change lap (realVariables p q) (c • F.val) = 0
    simp only [lap,smul_eq_C_mul,pderiv_C_mul,←Finset.mul_sum]
    exact (congrArg (C c * ·) hF).trans (mul_zero _)

/-- Evaluation as functions of a complex tuple and a real tuple. -/
def evaluate (p q d : ℕ) : coefficients p q d →ₗ[ℂ]
    (EuclideanSpace ℂ (Fin p) → EuclideanSpace ℝ (Fin q) → ℂ) where
  toFun F z x := mixedEval z x F.val.val
  map_add' _ _ := funext fun _ => funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => funext fun _ => map_smul _ _ _

def mixedSpace (p q d : ℕ) := (evaluate p q d).range

theorem mem_mixedSpace (f : V → Y → ℂ) :
    f ∈ mixedSpace p q d ↔
      (∃ F : Q, F.totalDegree ≤ d ∧ ∀ z x, f z x = mixedEval z x F) ∧
      ∀ z, HarmonicOnNhd (f z) univ := by
  constructor
  · rintro ⟨F,rfl⟩
    exact ⟨⟨F.val.val,(mem_restrictTotalDegree ..).mp F.val.property,fun _ _ => rfl⟩,
      (harmonic_iff _).mpr F.property⟩
  rintro ⟨⟨F,hF,he⟩,hh⟩
  have h : f = fun z x => mixedEval z x F := funext fun z => funext (he z)
  rw [h] at hh
  exact ⟨⟨⟨F,(mem_restrictTotalDegree ..).mpr hF⟩,(harmonic_iff _).mp hh⟩,h.symm⟩

theorem finrank_mixedSpace (p q d : ℕ) :
    Module.finrank ℂ (mixedSpace p q d) = Module.finrank ℂ (coefficients p q d) := by
  apply LinearMap.finrank_range_of_inj
  rw [injective_iff_map_eq_zero]
  intro F hF
  exact Subtype.ext (Subtype.ext (zero_of_mixed_zero fun z x => congrFun (congrFun hF z) x))

theorem full_space (h : q = 0 ∨ d < 2) :
    Module.finrank ℂ (mixedSpace p q d) = (p+q+d).choose d := by
  have he : coefficients p q d = ⊤ := by
    refine eq_top_iff.mpr fun F _ => ?_
    change lap (realVariables p q) F.val = 0
    rcases h with rfl|hd
    · simp [realVariables,lap]
    exact lap_zero_of_degree_lt_two _ (((mem_restrictTotalDegree ..).mp F.property).trans_lt hd)
  rw [finrank_mixedSpace,he,finrank_top,finrank_degree_le,Fintype.card_sum,
    Fintype.card_fin,Fintype.card_fin]

/-- The first displayed formula in Lemma 2.9 when d ≥ 2. -/
theorem degree_add_two (p : ℕ) (hq : 0 < q) (r : ℕ) :
    Module.finrank ℂ (mixedSpace p q (r+2)) =
      (p+q+(r+2)).choose (r+2) - (p+q+r).choose r := by
  have he : coefficients p q (r+2) = LinearMap.ker (laplaceMap (realVariables p q) r) := by
    ext F
    rw [LinearMap.mem_ker]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  rw [finrank_mixedSpace,he]
  have h := (laplaceMap (realVariables p q) r).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (mixed_laplacian_surjective p hq r),finrank_top,
    finrank_degree_le,finrank_degree_le,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at h
  omega

/-- Lemma 2.9, with the second displayed convention for binomial
coefficients. With q positive it covers every nonnegative degree. -/
theorem lemma_2_9 (p : ℕ) (hq : 0 < q) (d : ℕ) :
    Module.finrank ℂ (mixedSpace p q d) =
      (p+q+d).choose (p+q) - (p+q+d-2).choose (p+q) := by
  match d with
  | 0 =>
    rw [full_space (Or.inr (by norm_num)),Nat.choose_eq_zero_of_lt
      (by omega : p+q+0-2 < p+q),Nat.sub_zero,Nat.choose_symm_add]
  | 1 =>
    rw [full_space (Or.inr (by norm_num)),Nat.choose_eq_zero_of_lt
      (by omega : p+q+1-2 < p+q),Nat.sub_zero,Nat.choose_symm_add]
  | r+2 =>
    rw [degree_add_two p hq, Nat.choose_symm_add,
      show p+q+(r+2)-2=p+q+r by omega,Nat.choose_symm_add]

end PaperMixed

end KahlerRigidity
