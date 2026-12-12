import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity

/-! Polynomial growth on a metric space and lifting along a nonexpanding projection. -/

noncomputable section

namespace KahlerRigidity

variable {Y X : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace X]

/-- Polynomial growth of integer order, the estimate in Definition 1.4. -/
def HasGrowth (p : Y) (d : ℕ) (f : Y → ℂ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ y, ‖f y‖ ≤ M * (1 + dist p y) ^ d

/-- Functions of growth at most `d`, with no holomorphicity requirement. -/
def growth (p : Y) (d : ℕ) : Submodule ℂ (Y → ℂ) where
  carrier := {f | HasGrowth p d f}
  zero_mem' := ⟨0, le_rfl, by simp⟩
  add_mem' := by
    rintro f g ⟨M, hM, hf⟩ ⟨N, hN, hg⟩
    refine ⟨M+N, add_nonneg hM hN, fun y => ?_⟩
    rw [Pi.add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hf y) (hg y))
  smul_mem' := by
    rintro c f ⟨M, hM, hf⟩
    refine ⟨‖c‖ * M, mul_nonneg (norm_nonneg _) hM, fun y => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf y) (norm_nonneg _)

/-- For an algebra of holomorphic functions `A`, this is the space O_d. -/
def growthSpace (A : Subalgebra ℂ (Y → ℂ)) (p : Y) (d : ℕ) :=
  A.toSubmodule ⊓ growth p d

theorem mem_growthSpace {A : Subalgebra ℂ (Y → ℂ)} {p : Y} {d : ℕ} {f : Y → ℂ} :
    f ∈ growthSpace A p d ↔ f ∈ A ∧ HasGrowth p d f := Iff.rfl

theorem HasGrowth.square {p : Y} {d : ℕ} {f : Y → ℂ} (hf : HasGrowth p d f) :
    HasGrowth p (2*d) (f ^ 2) := by
  obtain ⟨M, hM, h⟩ := hf
  refine ⟨M^2, sq_nonneg _, fun y => ?_⟩
  rw [Pi.pow_apply, norm_pow, Nat.mul_comm, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h y) _

theorem square_mem_growthSpace {A : Subalgebra ℂ (Y → ℂ)} {p : Y} {d : ℕ} {f : Y → ℂ}
    (hf : f ∈ growthSpace A p d) : f ^ 2 ∈ growthSpace A p (2*d) :=
  mem_growthSpace.mpr ⟨A.pow_mem hf.1 _, HasGrowth.square hf.2⟩

omit [PseudoMetricSpace Y] [PseudoMetricSpace X] in
/-- Lemma 2.6(i), in the generality of a transformation over a map. -/
theorem lift_invariant {π : X → Y} {τ : X → X} (h : π ∘ τ = π) (f : Y → ℂ) :
    (f ∘ π) ∘ τ = f ∘ π := by
  rw [Function.comp_assoc, h]

/-- The estimate used in Lemma 2.6(ii). -/
theorem HasGrowth.pullback {π : X → Y} {p : Y} {q : X} {d : ℕ} {f : Y → ℂ}
    (hf : HasGrowth p d f) (hq : π q = p)
    (hπ : ∀ x, dist (π q) (π x) ≤ dist q x) : HasGrowth q d (f ∘ π) := by
  obtain ⟨M, hM, h⟩ := hf
  subst p
  refine ⟨M, hM, fun x => (h (π x)).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (hπ x) _) d) hM

/-- Pullback along a holomorphic nonexpanding map with a chosen lift of the basepoint. -/
def pullbackMap (A : Subalgebra ℂ (Y → ℂ)) (B : Subalgebra ℂ (X → ℂ))
    (π : X → Y) (p : Y) (q : X) (d : ℕ) (hq : π q = p)
    (hπ : ∀ x, dist (π q) (π x) ≤ dist q x)
    (hhol : ∀ f ∈ A, f ∘ π ∈ B) : growthSpace A p d →ₗ[ℂ] growthSpace B q d where
  toFun f := ⟨f.val ∘ π, mem_growthSpace.mpr ⟨hhol _ f.property.1,
    HasGrowth.pullback f.property.2 hq hπ⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pullback_injective (A : Subalgebra ℂ (Y → ℂ)) (B : Subalgebra ℂ (X → ℂ))
    (π : X → Y) (p : Y) (q : X) (d : ℕ) (hq : π q = p)
    (hπ : ∀ x, dist (π q) (π x) ≤ dist q x)
    (hhol : ∀ f ∈ A, f ∘ π ∈ B) (hs : Function.Surjective π) :
    Function.Injective (pullbackMap A B π p q d hq hπ hhol) := by
  intro f g h
  apply Subtype.ext
  funext y
  obtain ⟨x, rfl⟩ := hs y
  exact congrFun (congrArg Subtype.val h) x

end KahlerRigidity

