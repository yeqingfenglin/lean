import KahlerRigidity.FiniteFibersModel
import Mathlib.RingTheory.Nullstellensatz

/-!
# The irreducible affine model

The ideal of all polynomial equations on the joint tuple is prime by
analytic continuation. The tuple maps the regular locus off the same
exceptional divisor openly into the zero set of this ideal. Its image
is Zariski dense there, with no assertion of Zariski openness.
-/

noncomputable section
set_option autoImplicit false

open PoincareMT Filter Set
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.CheegerColding

variable {n k d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {p : X}
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ,E)

namespace GrowthFieldGenerators

open MvPolynomial

local notation "A" => MvPolynomial (Fin n) ℂ

variable (B : GrowthFieldGenerators n d p)

local notation "Y" => (E × (Fin B.k → ℂ))
local notation "T" => (Fin n ⊕ Fin B.k)
local notation "R" => MvPolynomial T ℂ

def equationsIdeal : Ideal R := vanishingIdeal ℂ (range B.values)

def affine : Set Y := {a | Sum.elim a.1 a.2 ∈ zeroLocus ℂ B.equationsIdeal}

omit [IsManifold Iₙ 1 X] in
theorem mem_equationsIdeal (P : R) :
    P ∈ B.equationsIdeal ↔ ∀ x, eval (B.values x) P = 0 := by
  rw [equationsIdeal,mem_vanishingIdeal_iff]
  constructor
  · exact fun h x => h _ (mem_range_self x)
  · rintro h _ ⟨x,rfl⟩
    exact h x

omit [IsManifold Iₙ 1 X] in
theorem mem_affine (a : Y) :
    a ∈ B.affine ↔ ∀ P : R, (∀ x, eval (B.values x) P = 0) → eval (Sum.elim a.1 a.2) P = 0 := by
  constructor
  · exact fun h P he => h P ((B.mem_equationsIdeal P).mpr he)
  · exact fun h P he => h P ((B.mem_equationsIdeal P).mp he)

omit [IsManifold Iₙ 1 X] in
theorem graphMap_mem_affine (x : X) : B.graphMap x ∈ B.affine :=
  (B.mem_affine _).mpr fun _ h => h x

omit [IsManifold Iₙ 1 X] in
theorem affine_closed : IsClosed B.affine := by
  have hc : Continuous (fun a : Y => Sum.elim a.1 a.2) := by
    apply continuous_pi
    rintro (i|j)
    · exact (continuous_apply i).comp continuous_fst
    · exact (continuous_apply j).comp continuous_snd
  have he : B.affine = ⋂ P : B.equationsIdeal,
      {a : Y | eval (Sum.elim a.1 a.2) P.val = 0} := by
    ext a
    rw [mem_iInter]
    exact ⟨fun h P => h _ P.2, fun h P hp => h ⟨P,hp⟩⟩
  rw [he]
  exact isClosed_iInter fun P =>
    isClosed_eq ((MvPolynomial.continuous_eval P.val).comp hc) continuous_const

omit [IsManifold Iₙ 1 X] in
theorem hull_subset_affine : B.hull ⊆ B.affine := by
  refine closure_minimal ?_ B.affine_closed
  rintro _ ⟨x,rfl⟩
  exact B.graphMap_mem_affine x

omit [IsManifold Iₙ 1 X] in
theorem polynomial_differentiable (P : R) :
    MDifferentiable Iₙ 𝓘(ℂ,ℂ) (fun x => eval (B.values x) P) := by
  have hval : MDifferentiable Iₙ 𝓘(ℂ,T → ℂ) B.values := by
    have hc (i) : MDifferentiable Iₙ 𝓘(ℂ,ℂ) (fun x => B.values x i) := (B.values_growth i).1
    intro x
    rw [mdifferentiableAt_iff]
    exact ⟨continuousAt_pi.mpr fun j => (hc j x).continuousAt,
      differentiableWithinAt_pi.mpr fun j => (hc j x).differentiableWithinAt_writtenInExtChartAt⟩
  exact (mdifferentiable_iff_differentiable.mpr
    ((AnalyticOnNhd.eval_mvPolynomial P).contDiff (n := 1) |>.differentiable one_ne_zero)).comp hval

theorem equationsIdeal_prime [ConnectedSpace X] : B.equationsIdeal.IsPrime := by
  constructor
  · intro he
    have h : (1 : R) ∈ B.equationsIdeal := he.symm ▸ Submodule.mem_top
    simpa using (B.mem_equationsIdeal _).mp h p
  · intro P Q h
    rw [B.mem_equationsIdeal] at h ⊢
    by_cases hP : ∀ x, eval (B.values x) P = 0
    · exact Or.inl hP
    right
    rw [B.mem_equationsIdeal]
    push Not at hP
    have hd := nonzero_dense (B.polynomial_differentiable P) hP
    intro x
    refine closure_minimal ?_ (isClosed_eq (B.polynomial_differentiable Q).continuous
      (continuous_const (y := 0))) (hd x)
    intro y hy
    have h' := h y
    rw [map_mul] at h'
    exact (mul_eq_zero.mp h').resolve_left hy

namespace Equations

variable {B} (M : Equations B)

omit [IsManifold Iₙ 1 X] in
theorem affine_subset : B.affine ⊆ M.variety := by
  obtain ⟨P,hP⟩ := M.variety_eq
  have h (i) (x : X) : eval (B.values x) (P i) = 0 := by
    have hx : B.graphMap x ∈ M.variety := fun j => M.roots j x
    rw [hP] at hx
    exact hx i
  rw [hP]
  exact fun a ha i => (B.mem_affine a).mp ha (P i) (h i)

def affineMap (x : M.good) : B.affine :=
  ⟨B.graphMap x,B.graphMap_mem_affine x⟩

omit [IsManifold Iₙ 1 X] in
theorem affineMap_continuous : Continuous M.affineMap :=
  (B.graphMap_continuous.comp continuous_subtype_val).subtype_mk _

theorem affineMap_open : IsOpenMap M.affineMap := by
  let j : B.affine → M.variety := Set.inclusion M.affine_subset
  have hj : Function.Injective j := Set.inclusion_injective _
  have hc : Continuous j := continuous_subtype_val.subtype_mk _
  intro W hw
  have he : M.affineMap '' W = j ⁻¹' (M.evaluation '' W) := by
    ext a
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,rfl⟩
    · rintro ⟨x,hx,he⟩
      exact ⟨x,hx,hj he⟩
  rw [he]
  exact (M.open_evaluation W hw).preimage hc

theorem affineMap_embedding
    (h : ∀ x, x ∈ HolomorphicImage.regular B.f → B.Interpolates x) :
    Topology.IsOpenEmbedding M.affineMap := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    M.affineMap_continuous ?_ M.affineMap_open
  exact fun _ _ he => M.injective_evaluation h (Subtype.ext (congrArg (fun a : B.affine => a.val) he))

theorem vanishing_on_good (P : R) :
    (∀ x ∈ M.good, eval (B.values x) P = 0) ↔ P ∈ B.equationsIdeal := by
  rw [B.mem_equationsIdeal]
  constructor
  · intro h x
    exact closure_minimal (fun y hy => h y hy)
      (isClosed_eq (B.polynomial_differentiable P).continuous (continuous_const (y := 0)))
      (M.good_dense x)
  · exact fun h x _ => h x

end Equations

end GrowthFieldGenerators

end KahlerRigidity.CheegerColding
