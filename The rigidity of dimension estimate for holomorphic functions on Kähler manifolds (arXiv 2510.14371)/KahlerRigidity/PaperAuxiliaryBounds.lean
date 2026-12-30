import KahlerRigidity.PaperAuxiliaryDimension
import Mathlib.Data.Nat.Choose.Bounds

/-!
# The purely real specialization and the growth of the dimensions

With p equal to zero, evaluation at the unique complex tuple identifies
the mixed space with the ordinary space of complex-valued harmonic
polynomials in q real variables.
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

def realSlice (q d : ℕ) : mixedSpace 0 q d →ₗ[ℂ] (EuclideanSpace ℝ (Fin q) → ℂ) where
  toFun f := f.val 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def harmonicSpace (q d : ℕ) := (realSlice q d).range

theorem mem_harmonicSpace (f : Y → ℂ) :
    f ∈ harmonicSpace q d ↔ HarmonicOnNhd f univ ∧
      ∃ P : MvPolynomial (Fin q) ℂ, P.totalDegree ≤ d ∧
        ∀ x : Y, f x = eval (fun i => (x i : ℂ)) P := by
  let r : Fin 0 ⊕ Fin q → Fin q := Sum.elim Fin.elim0 id
  constructor
  · rintro ⟨⟨F,hF⟩,rfl⟩
    obtain ⟨⟨P,hP,he⟩,hh⟩ := (mem_mixedSpace F).mp hF
    refine ⟨hh 0,rename r P,(totalDegree_rename_le _ _).trans hP,fun y => ?_⟩
    change F 0 y = _
    rw [he,eval_rename,eval_coords]
    apply congrArg (fun w => eval w P)
    funext j
    cases j with
    | inl i => exact Fin.elim0 i
    | inr _ => rfl
  rintro ⟨hh,P,hP,he⟩
  let F := fun _ : EuclideanSpace ℂ (Fin 0) => f
  have hF : F ∈ mixedSpace 0 q d := by
    refine (mem_mixedSpace F).mpr ⟨⟨rename Sum.inr P,(totalDegree_rename_le _ _).trans hP,
      fun z x => ?_⟩,fun _ => hh⟩
    rw [eval_coords,eval_rename]
    exact he x
  exact ⟨⟨F,hF⟩,rfl⟩

/-- Remark 2.10. -/
theorem remark_2_10 (hq : 0 < q) (d : ℕ) :
    Module.finrank ℂ (harmonicSpace q d) =
      (q+d).choose q - (q+d-2).choose q := by
  have hi : Function.Injective (realSlice q d) := by
    intro f g h
    apply Subtype.ext
    funext z
    rw [Subsingleton.elim z 0]
    exact h
  rw [harmonicSpace,LinearMap.finrank_range_of_inj hi,lemma_2_9 0 hq d,zero_add]

theorem difference_bound (k : ℕ) (hd : 0 < d) :
    (k+d).choose k - (k+d-2).choose k ≤ 2^k * d^(k-1) := by
  cases k with
  | zero => simp
  | succ m =>
    have h₁ := Nat.choose_succ_succ (m+d) m
    have h₂ := Nat.choose_succ_succ (m+d-1) m
    rw [show (m+d-1).succ=m+d by omega] at h₂
    have h₃ := Nat.choose_le_choose m (by omega : m+d-1 ≤ m+d)
    have he : (m+d).choose m ≤ (2*d)^m :=
      (Nat.choose_le_sub_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
    rw [mul_pow] at he
    rw [Nat.succ_sub_one,pow_succ]
    rw [show m.succ + d = m+d+1 by omega,show m+d+1-2 = m+d-1 by omega]
    rw [Nat.mul_right_comm]
    simp only [Nat.succ_eq_add_one] at h₁ h₂
    omega

/-- Remark 2.11(i), with an explicit constant at every positive degree. -/
theorem remark_2_11_i (hq : 0 < q) (hd : 0 < d) :
    Module.finrank ℂ (harmonicSpace q d) ≤ 2^q * d^(q-1) := by
  rw [remark_2_10 hq]
  exact difference_bound _ hd

/-- Remark 2.11(ii), with an explicit constant at every positive degree. -/
theorem remark_2_11_ii (p : ℕ) (hq : 0 < q) (hd : 0 < d) :
    Module.finrank ℂ (mixedSpace p q d) ≤ 2^(p+q) * d^(p+q-1) := by
  rw [lemma_2_9 p hq]
  exact difference_bound _ hd

end PaperMixed

end KahlerRigidity
