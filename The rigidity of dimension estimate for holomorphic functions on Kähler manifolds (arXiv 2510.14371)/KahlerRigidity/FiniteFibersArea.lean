import KahlerRigidity.FiniteFibersAtlas

/-!
# Global area formula for a holomorphic map

Integrating the squared complex Jacobian against a weight in the target
gives the integral of that weight counted with regular multiplicity.
This proves independence of the choice of regular atlas.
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

/-- Multiplicity counting distinct regular preimages. -/
def multiplicity (F : X → E) (y : E) : ℝ≥0∞ :=
  (regular F ∩ F ⁻¹' {y}).encard.toENNReal

namespace RegularAtlas

variable (A : RegularAtlas F)

/-- Weighted Jacobian mass, integrated entirely in the source charts. -/
def mass (W : E → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' i, ∫⁻ z in A.domain i, ENNReal.ofReal (‖(fderiv ℂ (A.localMap i) z).det‖^2) *
    W (A.localMap i z)

omit [IsManifold Iₙ 1 X] in
theorem fiber_card (y : E) :
    (regular F ∩ F ⁻¹' {y}).encard = {i | y ∈ A.target i}.encard := by
  let S := regular F ∩ F ⁻¹' {y}
  let T := {i | y ∈ A.target i}
  have h (x : S) : ∃ i, x.val ∈ A.cell i := by
    rw [← mem_iUnion,A.cell_union]
    exact x.2.1
  choose i hi using h
  let f : S → T := fun x => ⟨i x,x.val,hi x,x.2.2⟩
  have hinj : Function.Injective f := by
    intro x x' hx
    have he : i x = i x' := congrArg Subtype.val hx
    have h' : x'.val ∈ A.cell (i x) := he.symm ▸ hi x'
    exact Subtype.ext (A.inj _ (A.cell_patch _ (hi x)) (A.cell_patch _ h')
      ((show F x = y from x.2.2).trans (show F x' = y from x'.2.2).symm))
  have hsur : Function.Surjective f := by
    intro j
    obtain ⟨x,hx,hz⟩ := j.2
    have hr : x ∈ regular F := by
      rw [← A.cell_union]
      exact mem_iUnion.mpr ⟨j.val,hx⟩
    let x' : S := ⟨x,hr,hz⟩
    refine ⟨x',Subtype.ext ?_⟩
    change i x' = j.val
    by_contra hn
    exact disjoint_left.mp (A.cell_disjoint hn) (hi x') hx
  exact Set.encard_congr (Equiv.ofBijective f ⟨hinj,hsur⟩)

omit [IsManifold Iₙ 1 X] in
theorem count_weight (W : E → ℝ≥0∞) (y : E) :
    multiplicity F y * W y = ∑' i, (A.target i).indicator W y := by
  let T := {i | y ∈ A.target i}
  rw [multiplicity,A.fiber_card,← ENat.card_coe_set_eq,← ENNReal.tsum_const]
  rw [tsum_subtype T (fun _ => W y)]
  refine tsum_congr fun i => ?_
  by_cases hi : y ∈ A.target i
  · rw [indicator_of_mem (show i ∈ T from hi),indicator_of_mem hi]
  · rw [indicator_of_notMem (show i ∉ T from hi),indicator_of_notMem hi]

theorem mass_eq (hf : MDifferentiable Iₙ Iₙ F) {W : E → ℝ≥0∞} (hw : Measurable W) :
    A.mass W = ∫⁻ y, multiplicity F y * W y := by
  simp_rw [A.count_weight W]
  rw [lintegral_tsum (fun i => (hw.indicator (A.target_measurable hf i)).aemeasurable)]
  refine tsum_congr fun i => ?_
  rw [lintegral_indicator (A.target_measurable hf i)]
  exact A.local_area hf i W

theorem mass_eq_of_atlas (hf : MDifferentiable Iₙ Iₙ F) {W : E → ℝ≥0∞} (hw : Measurable W)
    (A' : RegularAtlas F) : A.mass W = A'.mass W := by
  rw [A.mass_eq hf hw,A'.mass_eq hf hw]

end RegularAtlas

end KahlerRigidity.CheegerColding.HolomorphicImage
