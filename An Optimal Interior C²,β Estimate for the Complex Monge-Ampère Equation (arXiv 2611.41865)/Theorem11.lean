import InteriorRough

/-!
# Theorem 1.1 and Corollary 1.1

The estimate uses the canonical measure on Borel sets. The Hölder
bound gives integrability of the density. The smoothness statement
on an arbitrary open set uses the local measure with no finite-mass
requirement on the whole domain.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
open MeasureTheory Metric Set Laplacian PshLines KEBall.BedfordTaylor
open scoped ENNReal ContDiff
open PshLines.FirstPass (ComplexModel)
open PDEWeak
noncomputable section
namespace PaperExample

variable {n : ℕ}
local notation "X" => ComplexModel n
local notation "B₂" => ball (0:X) 2
local notation "B₁" => ball (0:X) 1

theorem theorem_1_1 (hn : 2 ≤ n) (α β U m M : ℝ)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hU : 0 ≤ U) (hM : 0 ≤ M) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u f : X → ℝ)
      (hu : ContDiffOn ℝ 1 u B₂)
      (hp : PlurisubharmonicOn (fun z => (u z : EReal)) B₂),
      (⨆ z : B₂, ‖u z‖ₑ) + (⨆ z : B₂, ‖fderiv ℝ u z‖ₑ) +
        eHolderNorm α.toNNReal ((B₂).domRestrict (fderiv ℝ u)) ≤ ENNReal.ofReal U →
      (∀ s : Set X, MeasurableSet s →
        (topMeasure (locally_bounded_psh (Ω := interiorBall (0:X))
          hu.continuousOn hp) s : EReal) =
          (((n.factorial : ℝ) / Real.pi^n) * (∫ z in s ∩ B₂, f z) : ℝ)) →
      (⨆ z : B₂, ‖f z‖ₑ) + eHolderNorm β.toNNReal ((B₂).domRestrict f) ≤ ENNReal.ofReal M →
      m ≤ ⨅ z : B₂, f z →
      ContDiffOn ℝ 2 u B₁ ∧
        (⨆ z : B₁, ‖u z‖ₑ) + (⨆ z : B₁, ‖fderiv ℝ u z‖ₑ) +
          (⨆ z : B₁, ‖fderiv ℝ (fderiv ℝ u) z‖ₑ) +
          eHolderNorm β.toNNReal ((B₁).domRestrict (fderiv ℝ (fderiv ℝ u))) ≤
            ENNReal.ofReal C := by
  obtain ⟨C,hC,h⟩ := interior_c2beta_full_norm hn hα hα1 hβ hβ1 hU hM hm
  refine ⟨C,hC,?_⟩
  intro u f hu hp hsize he hf hfloor
  have hs : supNormOn f B₂ ≤ ENNReal.ofReal M := (le_add_right le_rfl).trans hf
  have hh : holderSeminormOn f B₂ β ≤ ENNReal.ofReal M := (le_add_left le_rfl).trans hf
  have hc := (holderSeminormOn_le_iff_holderOnWith.mp hh).continuousOn (Real.toNNReal_pos.mpr hβ)
  have hi : IntegrableOn f B₂ volume := by
    refine Integrable.mono' (integrableOn_const (C := M) measure_ball_lt_top.ne)
      (hc.aestronglyMeasurable measurableSet_ball) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact (supNormOn_le_iff hM).mp hs z hz
  have hmeas : HasDeterminantDensity
      (locally_bounded_psh (Ω := interiorBall (0:X)) hu.continuousOn hp) f := by
    intro s hs'
    rw [Measure.restrict_restrict hs']
    exact he s hs'
  exact h 0 u f ((btSolution_iff_determinant_density _ hi).mpr hmeas).equation hu hsize hf hfloor

theorem corollary_1_1 (hn : 2 ≤ n) (α : ℝ) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (Ω : TopologicalSpace.Opens X) (u f : X → ℝ)
    (hu : ContDiffOn ℝ 1 u Ω)
    (hp : PlurisubharmonicOn (fun z => (u z : EReal)) Ω)
    (hg : ∃ K : NNReal, HolderOnWith K α.toNNReal (fderiv ℝ u) Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hpos : ∀ z ∈ Ω, 0 < f z)
    (he : topMeasure (locally_bounded_psh (Ω := Ω) hu.continuousOn hp) =
      (volume.restrict (Ω : Set X)).withDensity
        (fun z => ENNReal.ofReal ((n.factorial : ℝ) / Real.pi^n * f z))) :
    ContDiffOn ℝ ∞ u Ω :=
  interior_smooth hn hα hα1 ((local_measure_iff_top_measure _).mpr he) hu hg hf hpos

#print axioms theorem_1_1
#print axioms corollary_1_1
#check theorem_1_1
#check corollary_1_1

end PaperExample
