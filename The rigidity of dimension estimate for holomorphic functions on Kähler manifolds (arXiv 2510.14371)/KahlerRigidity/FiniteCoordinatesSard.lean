import KahlerRigidity.FiniteCoordinatesQuotient
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The actual fibers of polynomial-growth coordinates

Sard's theorem in equal dimensions gives regularity of every preimage
over almost every target point. These fibers are closed and discrete,
hence finite on compact subsets. Infinite multiplicity would force an
unbounded sequence agreeing on the entire growth algebra.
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


open MeasureTheory TopologicalSpace

namespace HolomorphicImage

open private jac regular_iff from KahlerRigidity.CheegerColding.HolomorphicImageCritical

theorem regular_fibers_ae [SecondCountableTopology X] {f : X → E}
    (hf : MDifferentiable Iₙ Iₙ f) :
    ∀ᵐ z : E ∂volume, f ⁻¹' {z} ⊆ regular f := by
  let S := (regular f)ᶜ
  have local_zero (p : X) : volume (f '' (S ∩ (chartAt E p).source)) = 0 := by
    let e := chartAt E p
    let F := f ∘ e.symm
    let T := S ∩ e.source
    have hs : f '' T ⊆ F '' (e '' T) := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨e x,mem_image_of_mem e hx,congrArg f (e.left_inv hx.2)⟩
    apply measure_mono_null hs
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
      (f' := fun y => (fderiv ℂ F y).restrictScalars ℝ) volume
    · rintro _ ⟨x,hx,rfl⟩
      have h := analytic_in_chart hf p _ (e.map_source hx.2)
      exact (h.differentiableAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    · rintro _ ⟨x,hx,rfl⟩
      let A := fderiv ℂ F (e x)
      change LinearMap.det (A.restrictScalars ℝ).toLinearMap = 0
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot, ne_eq, LinearMap.ker_eq_bot]
      have hz := not_ne_iff.mp (mt (regular_iff hf p hx.2).mpr hx.1)
      unfold jac at hz
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot, ne_eq, LinearMap.ker_eq_bot] at hz
      exact hz
  have hzero : volume (f '' S) = 0 := by
    rcases isEmpty_or_nonempty X with he | hn
    · simp [Set.eq_empty_of_isEmpty S]
    obtain ⟨T,hcov⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover
      (fun x => (chartAt E x).source) (fun x => (chartAt E x).open_source)
      (fun x _ => mem_iUnion.mpr ⟨x,mem_chart_source _ _⟩)
    refine measure_mono_null ?_ (measure_iUnion_null fun i => local_zero (T i))
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov hx)
    exact mem_iUnion.mpr ⟨i,x,⟨hx,hi⟩,rfl⟩
  have hne : ∀ᵐ z ∂volume, z ∉ f '' S := by
    rw [ae_iff]
    convert hzero using 2
    ext z
    simp
  filter_upwards [hne] with z hz
  intro x hx
  exact Classical.byContradiction fun h => hz ⟨x,h,hx⟩

theorem discrete_fiber {f : X → E} (hf : MDifferentiable Iₙ Iₙ f)
    {z : E} (hr : f ⁻¹' {z} ⊆ regular f) : IsDiscrete (f ⁻¹' {z}) := by
  refine .of_openPartialHomeomorph f subset_rfl ?_
  have h : IsLocalHomeomorphOn f (f ⁻¹' {z}) := by
    refine IsLocalHomeomorphOn.mk _ _ fun x hx => ?_
    obtain ⟨e,he,heq,_⟩ := inverse_branch_of_regular hf (hr hx)
    exact ⟨e,he,heq⟩
  exact fun x hx => by
    obtain ⟨e,he,heq⟩ := h x hx
    exact ⟨e,he,heq.symm⟩

theorem compact_fiber_finite {f : X → E} (hf : MDifferentiable Iₙ Iₙ f)
    {z : E} (hr : f ⁻¹' {z} ⊆ regular f) {K : Set X} (hk : IsCompact K) :
    (K ∩ f ⁻¹' {z}).Finite :=
  (hk.inter_right (isClosed_singleton.preimage hf.continuous)).finite
    ((discrete_fiber hf hr).mono inter_subset_right)

end HolomorphicImage

namespace GrowthFieldGenerators

variable (B : GrowthFieldGenerators n d p)

theorem fibers_ae [SecondCountableTopology X] :
    ∀ᵐ z : E ∂volume, (B.f ⁻¹' {z} ⊆ HolomorphicImage.regular B.f) ∧
      (B.f ⁻¹' {z}).Countable ∧ (∀ K : Set X, IsCompact K → (K ∩ B.f ⁻¹' {z}).Finite) ∧
      (B.evaluate ⁻¹' {z}).Finite ∧ (B.evaluate ⁻¹' {z}).ncard ≤ B.k := by
  have hf := differentiable_of_coordinates B.coordinates
  filter_upwards [HolomorphicImage.regular_fibers_ae hf,B.finite_evaluations_ae] with z hz he
  exact ⟨hz,(HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (HolomorphicImage.discrete_fiber hf hz),fun _ hk =>
      HolomorphicImage.compact_fiber_finite hf hz hk,he⟩

/-- The field degree bounds the number of distinct growth evaluations
on the regular part of *every* fiber, even where denominators vanish. -/
theorem sharp_sheets {z : E} {a : Fin k → X} (h : B.Sheets z a) : k ≤ B.k := by
  obtain ⟨w,_,c,hc,hr,hi⟩ := B.fixed_sheets_near h (univ_mem : (univ : Set E) ∈ 𝓝 z)
  have hn := nearby_regular_values (differentiable_of_coordinates B.coordinates)
    B.continuous_extra hc hr hi
  have hp := volume.measure_pos_of_mem_nhds hn
  obtain ⟨y,⟨b,hb,_,hi'⟩,hy⟩ := ((frequently_ae_mem_iff.mpr hp.ne').and_eventually
    (ae_eval_ne_zero B.divisor_ne)).exists
  apply B.algebraic_bound hy (B.point ∘ b) hb
  exact fun _ _ he => hi' (congrArg (fun a : B.hull => a.val.2) he)

/-- Regularity of a target value suffices for the global bound on
polynomial-growth classes, without a genericity condition on z. -/
theorem regular_evaluation_bound {z : E} (hr : B.f ⁻¹' {z} ⊆ HolomorphicImage.regular B.f) :
    (B.evaluate ⁻¹' {z}).Finite ∧ (B.evaluate ⁻¹' {z}).ncard ≤ B.k := by
  let S := B.evaluate ⁻¹' {z}
  have bound {r : ℕ} (a : Fin r → S) (ha : Function.Injective a) : r ≤ B.k := by
    choose x hx using fun i => Quotient.mk_surjective (a i).val
    have hz (i) : B.f (x i) = z := by
      change B.evaluate (Quotient.mk _ (x i)) = z
      rw [hx]
      exact (a i).2
    refine B.sharp_sheets (z := z) (a := x) ⟨hz,fun i => hr (hz i),?_⟩
    intro i j hij he
    apply hij
    apply ha
    apply Subtype.ext
    rw [← hx,← hx]
    exact Quotient.sound he
  exact finite_ncard_of_lists bound

/-- An infinite regular fiber produces a fixed point and arbitrarily
remote points having exactly its values for every growth order. -/
theorem unbounded_class [ProperSpace X] {z : E}
    (hr : B.f ⁻¹' {z} ⊆ HolomorphicImage.regular B.f) (h : (B.f ⁻¹' {z}).Infinite) :
    ∃ x, B.f x = z ∧ ∀ R : ℝ, ∃ y, R < dist y p ∧ SameValues n p x y := by
  classical
  have hf := (B.regular_evaluation_bound hr).1
  let S (a : Evaluations n p) := {y | Quotient.mk (growthEquiv n p) y = a}
  have hs : ∃ a ∈ B.evaluate ⁻¹' {z}, (S a).Infinite := by
    by_contra! hn
    apply h
    have hall := hf.biUnion (t := S) hn
    exact hall.subset fun y hy => mem_iUnion.mpr ⟨Quotient.mk _ y,mem_iUnion.mpr ⟨hy,rfl⟩⟩
  obtain ⟨a,ha,hi⟩ := hs
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective a
  refine ⟨x,ha,fun R => ?_⟩
  have hfin := HolomorphicImage.compact_fiber_finite (differentiable_of_coordinates B.coordinates)
    hr (isCompact_closedBall p R)
  by_contra! hn
  apply hi
  apply hfin.subset
  intro y hy
  have he : Quotient.mk (growthEquiv n p) y = Quotient.mk _ x := hy
  have hv : SameValues n p x y := Quotient.exact he.symm
  refine ⟨Metric.mem_closedBall.mpr (le_of_not_gt fun h' => hn y h' hv),?_⟩
  exact (congrArg B.evaluate he).trans ha

end GrowthFieldGenerators

end KahlerRigidity.CheegerColding
