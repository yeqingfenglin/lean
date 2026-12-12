import KahlerRigidity.Dimension
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Finite.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The jet argument of Theorem 3.1 and the thresholds in Corollary 3.2

The lower order and the pure Euclidean coefficients form a linear projection.
One must find a *single* nonzero function on which they all vanish. Bounding
the span of the monomials appearing separately in each Taylor expansion would
not justify this conclusion.
-/

noncomputable section

namespace KahlerRigidity

def N₁ (n d : ℕ) := (n + d).choose d

def N₂ (n d : ℕ) := N₁ n d - (n+d-2).choose (d-1)

def N₃ (n d : ℕ) := (n-1+d).choose d

/-- Number of lower order and pure Euclidean jet coefficients. -/
def splitThreshold (n k d : ℕ) := (n+(d-1)).choose (d-1) + (k+d-1).choose d

theorem threshold_eq {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    splitThreshold n (n-1) d = N₂ n d := by
  unfold splitThreshold N₂ N₁
  rw [show n + d = (n+d-1) + 1 by omega,
      show n - 1 + d - 1 = n + d - 2 by omega]
  have h₁ : (n+d-1+1).choose d = (n+d-1).choose (d-1) + (n+d-1).choose d := by
    simpa only [Nat.sub_add_cancel hd] using Nat.choose_succ_succ' (n+d-1) (d-1)
  have h₂ : (n+d-1).choose d = (n+d-2).choose (d-1) + (n+d-2).choose d := by
    simpa only [Nat.sub_add_cancel hd, show n+d-2+1 = n+d-1 by omega]
      using Nat.choose_succ_succ' (n+d-2) (d-1)
  rw [show n+d-1+1-2 = n+d-2 by omega, show n+(d-1) = n+d-1 by omega]
  omega

theorem threshold_le {n k d : ℕ} (hk : k < n) (hd : 1 ≤ d) :
    splitThreshold n k d ≤ N₂ n d := by
  rw [← threshold_eq (by omega) hd]
  exact Nat.add_le_add_left (Nat.choose_le_choose _ (by omega)) _

theorem third_le_second {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    N₃ n d ≤ N₂ n d := by
  unfold N₂ N₁ N₃
  have h₁ : (n+d).choose d = (n+d-1).choose (d-1) + (n+d-1).choose d := by
    simpa only [Nat.sub_add_cancel hd, show n+d-1+1 = n+d by omega]
      using Nat.choose_succ_succ' (n+d-1) (d-1)
  have h₂ := Nat.choose_le_choose (d-1) (show n+d-2 ≤ n+d-1 by omega)
  rw [show n-1+d = n+d-1 by omega]
  omega

theorem second_lt_first {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    N₂ n d < N₁ n d := by
  unfold N₂ N₁
  exact Nat.sub_lt (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

variable {σ τ E : Type*} [Fintype σ] [Fintype τ] [AddCommGroup E] [Module ℂ E]

/-- The coefficients recorded in the projection are all coefficients below
degree d and all coefficients of degree d supported only on the flat factor. -/
abbrev JetIndices (σ τ : Type*) (d : ℕ) :=
  {e : (σ ⊕ τ) →₀ ℕ // weight e ≤ d-1} ⊕ {a : τ →₀ ℕ // weight a = d}

theorem count_jet_indices (σ τ : Type*) [Fintype σ] [Fintype τ] (d : ℕ) :
    Nat.card (JetIndices σ τ d) =
      splitThreshold (Fintype.card σ + Fintype.card τ) (Fintype.card τ) d := by
  have : Finite {e : (σ ⊕ τ) →₀ ℕ // weight e ≤ d-1} :=
    (Finsupp.finite_of_degree_le (σ := σ ⊕ τ) (d-1)).to_subtype
  have : Finite {a : τ →₀ ℕ // weight a = d} :=
    (Finsupp.finite_of_degree_eq (σ := τ) d).to_subtype
  rw [JetIndices, Nat.card_sum, count_monomials, count_homogeneous, Fintype.card_sum]
  rfl

/-- Theorem 3.1, Step 1. The coefficient maps are linear in the function.
Injectivity of the full jet will only be needed to detect the surviving term. -/
theorem exists_vanishing_jet {d : ℕ} (hd : 1 ≤ d)
    (J : (σ →₀ ℕ) → (τ →₀ ℕ) → E →ₗ[ℂ] ℂ)
    (hdim : splitThreshold (Fintype.card σ + Fintype.card τ) (Fintype.card τ) d <
      Module.finrank ℂ E) :
    ∃ f : E, f ≠ 0 ∧
      (∀ b a, weight b + weight a < d → J b a f = 0) ∧
      (∀ a, weight a = d → J 0 a f = 0) := by
  have : Finite {e : (σ ⊕ τ) →₀ ℕ // weight e ≤ d-1} :=
    (Finsupp.finite_of_degree_le (σ := σ ⊕ τ) (d-1)).to_subtype
  have : Finite {a : τ →₀ ℕ // weight a = d} :=
    (Finsupp.finite_of_degree_eq (σ := τ) d).to_subtype
  let := Fintype.ofFinite (JetIndices σ τ d)
  let L : JetIndices σ τ d → E →ₗ[ℂ] ℂ :=
    Sum.elim (fun e => J (Finsupp.sumFinsuppEquivProdFinsupp e.val).1
      (Finsupp.sumFinsuppEquivProdFinsupp e.val).2) (fun a => J 0 a.val)
  have hker : ¬Function.Injective (LinearMap.pi L) := by
    intro h
    have h' := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, count_jet_indices] at h'
    exact hdim.not_ge h'
  rw [injective_iff_map_eq_zero] at hker
  push Not at hker
  obtain ⟨f, hf, hf₀⟩ := hker
  refine ⟨f, hf₀, ?_, ?_⟩
  · intro b a hba
    have h : weight (b.sumElim a) ≤ d - 1 := by
      have he : weight (b.sumElim a) = weight b + weight a :=
        Finsupp.sum_sumElim b a (fun _ j => j)
      omega
    have hz := congrFun hf (Sum.inl ⟨b.sumElim a, h⟩)
    change J (Finsupp.sumFinsuppEquivProdFinsupp (b.sumElim a)).1
      (Finsupp.sumFinsuppEquivProdFinsupp (b.sumElim a)).2 f = 0 at hz
    have he : Finsupp.sumFinsuppEquivProdFinsupp (b.sumElim a) = (b,a) :=
      Finsupp.sumFinsuppEquivProdFinsupp.apply_symm_apply (b,a)
    rwa [he] at hz
  · intro a ha
    exact congrFun hf (Sum.inr ⟨a, ha⟩)

end KahlerRigidity

