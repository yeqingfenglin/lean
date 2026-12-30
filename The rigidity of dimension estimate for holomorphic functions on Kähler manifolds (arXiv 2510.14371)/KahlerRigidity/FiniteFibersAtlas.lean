import KahlerRigidity.CheegerColding.ProperCoordinates
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex

/-!
# A countable partition of the regular locus

On each part both a source chart and the given holomorphic map are
injective. We use the complex Jacobian squared in the source chart.
Disjointing the cover avoids counting any source point twice.
-/

noncomputable section
set_option autoImplicit false

open PoincareMT Filter Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Bundle Topology ENNReal

namespace KahlerRigidity.CheegerColding.HolomorphicImage

variable {n k : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ,E)
variable {F : X → Fin n → ℂ}

/-- Open subsets on which the map and the corresponding chart are both
injective, covering exactly the regular locus. -/
structure RegularAtlas (F : X → Fin n → ℂ) where
  center : ℕ → X
  patch : ℕ → Set X
  isOpen : ∀ i, IsOpen (patch i)
  source : ∀ i, patch i ⊆ (chartAt E (center i)).source
  inj : ∀ i, InjOn F (patch i)
  cover : ⋃ i, patch i = regular F

namespace RegularAtlas

theorem nonempty [Nonempty X] [SecondCountableTopology X] (hf : MDifferentiable Iₙ Iₙ F) :
    Nonempty (RegularAtlas F) := by
  classical
  have h (p : X) : ∃ U : Set X, IsOpen U ∧ U ⊆ (chartAt E p).source ∧
      U ⊆ regular F ∧ InjOn F U ∧ (p ∈ regular F → p ∈ U) := by
    by_cases hp : p ∈ regular F
    · obtain ⟨e,he,heq,_⟩ := inverse_branch_of_regular hf hp
      refine ⟨(chartAt E p).source ∩ regular F ∩ e.source,
        ((chartAt E p).open_source.inter (regular_open hf)).inter e.open_source,
        fun _ h => h.1.1,fun _ h => h.1.2,?_,fun _ => ⟨⟨mem_chart_source _ _,hp⟩,he⟩⟩
      intro x hx y hy hxy
      exact e.injOn hx.2 hy.2 ((heq hx.2).symm.trans (hxy.trans (heq hy.2)))
    · exact ⟨∅,isOpen_empty,empty_subset _,empty_subset _,injOn_empty _,fun h => (hp h).elim⟩
  choose U ho hs hr hi hp using h
  obtain ⟨p,hp'⟩ := (HereditarilyLindelofSpace.isLindelof (regular F)).indexed_countable_subcover
    U ho (fun x hx => mem_iUnion.mpr ⟨x,hp x hx⟩)
  exact ⟨⟨p,fun i => U (p i),fun _ => ho _,fun _ => hs _,fun _ => hi _,
    Subset.antisymm (iUnion_subset fun _ => hr _) hp'⟩⟩

variable (A : RegularAtlas F)

def cell (i : ℕ) : Set X := disjointed A.patch i

def chart (i : ℕ) := chartAt E (A.center i)

def domain (i : ℕ) : Set E := A.chart i '' A.cell i

def target (i : ℕ) : Set E := F '' A.cell i

def localMap (i : ℕ) : E → E := F ∘ (A.chart i).symm

omit [IsManifold Iₙ 1 X] in
theorem cell_patch (i : ℕ) : A.cell i ⊆ A.patch i := disjointed_le _ _

omit [IsManifold Iₙ 1 X] in
theorem cell_source (i : ℕ) : A.cell i ⊆ (A.chart i).source :=
  (A.cell_patch i).trans (A.source i)

omit [IsManifold Iₙ 1 X] in
theorem cell_union : ⋃ i, A.cell i = regular F := by
  unfold cell
  rw [iUnion_disjointed,A.cover]

omit [IsManifold Iₙ 1 X] in
theorem cell_disjoint {i j : ℕ} (h : i ≠ j) : Disjoint (A.cell i) (A.cell j) :=
  disjoint_disjointed A.patch h

omit [IsManifold Iₙ 1 X] in
theorem domain_measurable (i : ℕ) : MeasurableSet (A.domain i) := by
  have hc : InjOn (A.chart i) (A.patch i) := (A.chart i).injOn.mono (A.source i)
  have ho : IsOpen ((Finset.Iio i).sup A.patch) := by
    rw [Finset.sup_eq_iSup]
    exact isOpen_iUnion fun j => isOpen_iUnion fun _ => A.isOpen j
  unfold domain cell
  rw [disjointed_apply,hc.image_sdiff]
  exact ((A.chart i).isOpen_image_of_subset_source (A.isOpen i) (A.source i)).measurableSet.diff
    ((A.chart i).isOpen_image_of_subset_source ((A.isOpen i).inter ho)
      (inter_subset_left.trans (A.source i))).measurableSet

omit [IsManifold Iₙ 1 X] in
theorem image_domain (i : ℕ) : A.localMap i '' A.domain i = A.target i := by
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,(congrArg F ((A.chart i).left_inv (A.cell_source i hx))).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,mem_image_of_mem (A.chart i) hx,congrArg F ((A.chart i).left_inv (A.cell_source i hx))⟩

omit [IsManifold Iₙ 1 X] in
theorem localMap_inj (i : ℕ) : InjOn (A.localMap i) (A.domain i) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
  simp only [localMap,Function.comp_apply,(A.chart i).left_inv (A.cell_source i hx),
    (A.chart i).left_inv (A.cell_source i hy)] at he
  exact congrArg _ (A.inj i (A.cell_patch i hx) (A.cell_patch i hy) he)

theorem localMap_derivative (hf : MDifferentiable Iₙ Iₙ F) (i : ℕ) (z : E)
    (hz : z ∈ A.domain i) :
    HasFDerivWithinAt (A.localMap i) ((fderiv ℂ (A.localMap i) z).restrictScalars ℝ)
      (A.domain i) z := by
  obtain ⟨x,hx,rfl⟩ := hz
  exact ((analytic_in_chart hf (A.center i) _
    ((A.chart i).map_source (A.cell_source i hx))).differentiableAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt

theorem target_measurable (hf : MDifferentiable Iₙ Iₙ F) (i : ℕ) :
    MeasurableSet (A.target i) := by
  rw [← A.image_domain]
  exact measurable_image_of_fderivWithin (A.domain_measurable i)
    (A.localMap_derivative hf i) (A.localMap_inj i)

private theorem abs_real_det (L : E →L[ℂ] E) :
    |(L.restrictScalars ℝ).det| = ‖L.det‖^2 := by
  change |LinearMap.det (L.toLinearMap.restrictScalars ℝ)| = ‖LinearMap.det L.toLinearMap‖^2
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply,Complex.normSq_eq_norm_sq,
    abs_of_nonneg (sq_nonneg _)]

/-- Local change of variables for nonnegative target weights. -/
theorem local_area (hf : MDifferentiable Iₙ Iₙ F) (i : ℕ) (W : E → ℝ≥0∞) :
    (∫⁻ z in A.domain i, ENNReal.ofReal (‖(fderiv ℂ (A.localMap i) z).det‖^2) *
      W (A.localMap i z)) = ∫⁻ y in A.target i, W y := by
  rw [← A.image_domain,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (A.domain_measurable i) (A.localMap_derivative hf i) (A.localMap_inj i)]
  simp only [abs_real_det]

end RegularAtlas

end KahlerRigidity.CheegerColding.HolomorphicImage
