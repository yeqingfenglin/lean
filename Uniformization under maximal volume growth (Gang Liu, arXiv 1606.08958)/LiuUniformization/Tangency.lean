import KahlerRigidity.Manifold
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Testing infinitesimal tangency on finitely many points

For each point of an immersion, tangency of an ambient affine field is
a linear condition on its coefficients. A finite family of the constraints
has the same solution space as the entire family. Testing endomorphisms
of a fixed space of functions instead makes the test independent of the
choice of basis in equation (6.2).
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Module KahlerRigidity
open scoped Manifold

namespace LiuUniformization

/-- At each step one point removes at least one dimension of admissible
parameters. No topology or countability of the index set is required. -/
theorem finite_submodule_test {E X : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (Q : X → Submodule ℂ E) :
    ∃ s : Finset X, s.card ≤ finrank ℂ E ∧ ∀ u : E, (∀ x ∈ s, u ∈ Q x) → ∀ x, u ∈ Q x := by
  classical
  suffices aux : ∀ k : ℕ, ∀ W : Submodule ℂ E, finrank ℂ W ≤ k →
      ∃ s : Finset X, s.card ≤ k ∧ ∀ u ∈ W, (∀ x ∈ s, u ∈ Q x) → ∀ x, u ∈ Q x by
    obtain ⟨s, hs, ht⟩ := aux (finrank ℂ E) ⊤ (finrank_top _ _).le
    exact ⟨s, hs, fun u => ht u Submodule.mem_top⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro W hW
    by_cases hall : ∀ x, W ≤ Q x
    · exact ⟨∅, Nat.zero_le _, fun _ hu _ x => hall x hu⟩
    obtain ⟨z, hz⟩ := not_forall.mp hall
    have hlt : W ⊓ Q z < W := lt_of_le_not_ge inf_le_left (fun h => hz (h.trans inf_le_right))
    have hdim := (Submodule.finrank_lt_finrank_of_lt hlt).trans_le hW
    obtain ⟨s, hs, ht⟩ := ih _ hdim (W ⊓ Q z) le_rfl
    refine ⟨insert z s, ?_, fun u hu h => ht u ⟨hu, h z (Finset.mem_insert_self _ _)⟩
      (fun x hx => h x (Finset.mem_insert_of_mem hx))⟩
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_of_lt (hs.trans_lt hdim))

private theorem finite_end_test {U X : Type*} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (Q : X → Submodule ℂ (Module.End ℂ U)) :
    ∃ s : Finset X, s.card ≤ (finrank ℂ U)^2 ∧
      ∀ L : Module.End ℂ U, (∀ x ∈ s, L ∈ Q x) → ∀ x, L ∈ Q x := by
  obtain ⟨s, hs, ht⟩ := finite_submodule_test (E := U →ₗ[ℂ] U) Q
  refine ⟨s, ?_, ht⟩
  simpa only [finrank_linearMap, pow_two] using hs

variable {n N : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "E" => (Fin N → ℂ)
local notation "Bₙ" => Matrix (Fin N) (Fin N) ℂ
local notation "Iₙ" => 𝓘(ℂ, Fin n → ℂ)
local notation "Iᴺ" => 𝓘(ℂ, E)
local notation "I₁" => 𝓘(ℂ, ℂ)

private def affineEval (z : E) : (Bₙ × E) →ₗ[ℂ] E where
  toFun p i := p.2 i + ∑ j, p.1 j i * z j
  map_add' p q := by
    funext i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.add_apply, add_mul,
      Finset.sum_add_distrib, add_add_add_comm]
  map_smul' a p := by
    funext i
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.smul_apply,
      RingHom.id_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]

/-- A single set of at most `N² + N` points tests every affine field in
the indicated coordinates, including arbitrary constant terms. -/
theorem finite_tangency_bound (F : X → E) :
    ∃ s : Finset X, s.card ≤ N * N + N ∧ ∀ (B : Bₙ) (c : E),
      (∀ x ∈ s, ∃ v : TangentSpace Iₙ x, mfderiv Iₙ Iᴺ F x v =
        fun i => c i + ∑ j, B j i * F x j) →
      ∀ x, ∃ v : TangentSpace Iₙ x, mfderiv Iₙ Iᴺ F x v =
        fun i => c i + ∑ j, B j i * F x j := by
  let Q := fun x => (LinearMap.range (mvfderiv Iₙ F x).toLinearMap).comap (affineEval (F x))
  obtain ⟨s, hs, ht⟩ := finite_submodule_test Q
  refine ⟨s, ?_, fun B c => ht (B, c)⟩
  simpa only [finrank_prod, finrank_matrix, finrank_self, finrank_pi, Fintype.card_fin,
    mul_one] using hs

theorem finite_tangency (F : X → E) :
    ∃ s : Finset X, ∀ (B : Bₙ) (c : E),
      (∀ x ∈ s, ∃ v : TangentSpace Iₙ x, mfderiv Iₙ Iᴺ F x v =
        fun i => c i + ∑ j, B j i * F x j) →
      ∀ x, ∃ v : TangentSpace Iₙ x, mfderiv Iₙ Iᴺ F x v =
        fun i => c i + ∑ j, B j i * F x j := by
  obtain ⟨s, _, ht⟩ := finite_tangency_bound (n := n) F
  exact ⟨s, ht⟩

variable (V : Submodule ℂ (holomorphicAlgebra n (X := X)))

private def tangentEndomorphisms (x : X) : Submodule ℂ (Module.End ℂ V) where
  carrier := {L | ∃ v : TangentSpace Iₙ x, ∀ f : V, mvfderiv Iₙ f.val.val x v = (L f).val.val x}
  zero_mem' := ⟨0, fun f => map_zero (mvfderiv Iₙ f.val.val x)⟩
  add_mem' := by
    rintro L M ⟨v, hv⟩ ⟨w, hw⟩
    exact ⟨v + w, fun f => (map_add _ v w).trans (congrArg₂ (· + ·) (hv f) (hw f))⟩
  smul_mem' := by
    rintro c L ⟨v, hv⟩
    exact ⟨c • v, fun f => (map_smul (mvfderiv Iₙ f.val.val x) c v).trans
      (congrArg (c • ·) (hv f))⟩

variable [FiniteDimensional ℂ V]

/-- The same sample works for every basis and every endomorphism of `V`. -/
theorem finite_tangency_space_bound :
    ∃ s : Finset X, s.card ≤ (finrank ℂ V)^2 ∧ ∀ L : Module.End ℂ V,
      (∀ x ∈ s, ∃ v : TangentSpace Iₙ x, ∀ f : V,
        mfderiv Iₙ I₁ f.val.val x v = (L f).val.val x) →
      ∀ x, ∃ v : TangentSpace Iₙ x, ∀ f : V, mfderiv Iₙ I₁ f.val.val x v = (L f).val.val x := by
  exact finite_end_test (U := V) (tangentEndomorphisms V)

theorem finite_tangency_space :
    ∃ s : Finset X, ∀ L : Module.End ℂ V,
      (∀ x ∈ s, ∃ v : TangentSpace Iₙ x, ∀ f : V,
        mfderiv Iₙ I₁ f.val.val x v = (L f).val.val x) →
      ∀ x, ∃ v : TangentSpace Iₙ x, ∀ f : V, mfderiv Iₙ I₁ f.val.val x v = (L f).val.val x := by
  obtain ⟨s, _, ht⟩ := finite_tangency_space_bound V
  exact ⟨s, ht⟩

end LiuUniformization
