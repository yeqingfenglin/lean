import KahlerRigidity.FiniteCoordinatesProper
import KahlerRigidity.FiniteCoordinatesNull

/-!
# Fibers modulo equality on the full polynomial-growth algebra

The evaluation quotient is Hausdorff. Its projection to the basic
coordinates is a finite covering on a dense open subset of the target.
For almost every target point its fiber has size at most the number of
extra generators, even without imposing regularity on the preimages.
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

variable (B : GrowthFieldGenerators n d p)

open MvPolynomial MeasureTheory

/-- Equality on all growth orders, with the quotient topology. -/
def growthEquiv (n : ℕ) {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
    (p : X) : Setoid X where
  r := SameValues n p
  iseqv := ⟨fun _ _ _ _ => rfl,fun h _ _ hv => (h _ _ hv).symm,
    fun h k _ _ hv => (h _ _ hv).trans (k _ _ hv)⟩

/-- The space of actual point evaluations on all polynomial-growth functions. -/
abbrev Evaluations (n : ℕ) {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
    (p : X) := Quotient (growthEquiv n p)

omit [IsManifold Iₙ 1 X] in
instance evaluations_t2 : T2Space (Evaluations n p) := by
  let I := {v : X → ℂ // ∃ l, v ∈ O n p l}
  let H (x : X) (i : I) := i.val x
  have hc : Continuous H := by
    refine continuous_pi fun i => ?_
    obtain ⟨_,hi⟩ := i.2
    exact (show MDifferentiable Iₙ 𝓘(ℂ,ℂ) i.val from hi.1).continuous
  have hr (x y : X) (h : (growthEquiv n p).r x y) : H x = H y := by
    ext i
    obtain ⟨l,hi⟩ := i.2
    exact h l i.val hi
  let F : Evaluations n p → I → ℂ := Quotient.lift H hr
  refine T2Space.of_injective_continuous (f := F) ?_ (continuous_quot_lift hr hc)
  rintro x y
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      intro he
      exact Quotient.sound (show SameValues n p x y from
        fun l v hv => congrFun he ⟨v,l,hv⟩)

/-- Projection from evaluations on all growth orders to the basic coordinates. -/
def evaluate : Evaluations n p → E :=
  Quotient.lift B.f (fun _ _ he => funext fun j => he _ _ (B.coordinates j))

omit [IsManifold Iₙ 1 X] in
theorem evaluate_continuous : Continuous B.evaluate :=
  continuous_quot_lift _ (differentiable_of_coordinates B.coordinates).continuous

omit [IsManifold Iₙ 1 X] in
theorem evaluation_sections : FiniteSectionsOn B.evaluate B.sheetLocus (d^n) :=
  B.finite_sections_of_factor (proj := Quotient.mk (growthEquiv n p))
    continuous_quotient_mk' Quotient.mk_surjective (fun _ => rfl)
    (fun _ _ he => funext fun i => (Quotient.exact he) _ _ (B.growth i))
    (fun _ _ he => Quotient.sound he)

omit [IsManifold Iₙ 1 X] in
theorem evaluation_covering : IsCoveringMapOn B.evaluate B.sheetLocus :=
  B.evaluation_sections.covering B.evaluate_continuous

omit [IsManifold Iₙ 1 X] in
theorem evaluation_compact {K : Set E} (hk : IsCompact K) (hs : K ⊆ B.sheetLocus) :
    IsCompact (B.evaluate ⁻¹' K) :=
  B.evaluation_sections.compact_preimage B.evaluate_continuous hk hs

/-- Forget all but the fixed finite tuple. -/
def forget : Evaluations n p → B.hull :=
  Quotient.lift B.point (fun _ _ he => Subtype.ext (Prod.ext
    (funext fun i => he _ _ (B.coordinates i)) (funext fun i => he _ _ (B.growth i))))

omit [IsManifold Iₙ 1 X] in
theorem projection_forget (x : Evaluations n p) : B.projection (B.forget x) = B.evaluate x := by
  induction x using Quotient.inductionOn
  rfl

omit [IsManifold Iₙ 1 X] in
theorem forget_injective {z : E} (hz : ∀ l, eval z (B.denominator l) ≠ 0) :
    InjOn B.forget (B.evaluate ⁻¹' {z}) := by
  intro x hx y hy he
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      change B.f x = z at hx
      change B.f y = z at hy
      have hu : B.extra x = B.extra y := congrArg (fun a : B.hull => a.val.2) he
      apply Quotient.sound
      intro l v hv
      obtain ⟨P,hP⟩ := B.represents l v hv
      apply mul_left_cancel₀ (hz l)
      have h1 := hP x
      have h2 := hP y
      rw [hx] at h1
      rw [hy] at h2
      rw [h1,h2]
      exact Finset.sum_congr rfl fun t _ => congrArg (_ * ·) (congrFun hu t)

omit [IsManifold Iₙ 1 X] in
theorem finite_evaluations_ae :
    ∀ᵐ z : E ∂volume, (B.evaluate ⁻¹' {z}).Finite ∧ (B.evaluate ⁻¹' {z}).ncard ≤ B.k := by
  have hall : ∀ᵐ z : E ∂volume, ∀ l, eval z (B.denominator l) ≠ 0 :=
    ae_all_iff.mpr fun l => ae_eval_ne_zero (B.nonzero l)
  filter_upwards [ae_eval_ne_zero B.divisor_ne,hall] with z hd hz
  obtain ⟨hf,hb⟩ := B.finite_fiber hd
  have hs : B.forget '' (B.evaluate ⁻¹' {z}) ⊆ B.projection ⁻¹' {z} := by
    rintro _ ⟨x,hx,rfl⟩
    rwa [mem_preimage,B.projection_forget]
  have hi := B.forget_injective hz
  exact ⟨(hf.subset hs).of_finite_image hi,
    hi.ncard_image.symm.le.trans ((ncard_le_ncard hs hf).trans hb)⟩

end GrowthFieldGenerators

end KahlerRigidity.CheegerColding
