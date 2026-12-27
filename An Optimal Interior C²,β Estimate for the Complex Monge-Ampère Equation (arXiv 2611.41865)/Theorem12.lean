import InteriorRough

/-!
# Theorem 1.2 on the two concentric balls

This type check spells out the equation on Borel sets, the density root,
the distributional test, and the three terms of the norm. The proof only
uses the library theorem and compactness of closed balls.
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

theorem theorem_1_2 (hn : 2 ≤ n) (α U m L M : ℝ)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hU : 0 ≤ U) (hm : 0 < m) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u f : X → ℝ)
      (hu : ContDiffOn ℝ 1 u B₂)
      (hp : PlurisubharmonicOn (fun z => (u z : EReal)) B₂),
      (⨆ z : B₂, ‖u z‖ₑ) + (⨆ z : B₂, ‖fderiv ℝ u z‖ₑ) +
        eHolderNorm α.toNNReal ((B₂).domRestrict (fderiv ℝ u)) ≤ ENNReal.ofReal U →
      (∀ s : Set X, MeasurableSet s →
        (topMeasure (locally_bounded_psh (Ω := interiorBall (0:X))
          hu.continuousOn hp) s : EReal) =
          (((n.factorial : ℝ) / Real.pi^n) * (∫ z in s ∩ B₂, f z) : ℝ)) →
      IntegrableOn f B₂ volume →
      (∀ᵐ z ∂volume.restrict B₂, m ≤ f z ^ (n:ℝ)⁻¹) →
      (∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B₂ →
        (∀ z, 0 ≤ φ z) → -L * (∫ z in B₂, φ z) ≤ ∫ z in B₂, f z ^ (n:ℝ)⁻¹ * (Δ φ) z) →
      (⨍ z in B₂, f z ^ (n:ℝ)⁻¹) ≤ M →
      ContDiffOn ℝ 1 u B₁ ∧
        (⨆ z : B₁, ‖u z‖ₑ) + (⨆ z : B₁, ‖fderiv ℝ u z‖ₑ) +
          eHolderNorm (1:ℝ).toNNReal ((B₁).domRestrict (fderiv ℝ u)) ≤ ENNReal.ofReal C ∧
        ∀ x ∈ B₁, ∀ y ∈ B₁, ‖fderiv ℝ u y - fderiv ℝ u x‖ ≤ C * dist y x := by
  obtain ⟨C,hC,h⟩ := interior_c11_theorem_1_2 hn hα hα1 hU hm hL M
  refine ⟨C,hC,?_⟩
  intro u f hu hp hsize he hf hfloor hl hav
  have hmeas : HasDeterminantDensity
      (locally_bounded_psh (Ω := interiorBall (0:X)) hu.continuousOn hp) f := by
    intro s hs
    rw [Measure.restrict_restrict hs]
    exact he s hs
  have hlow : InteriorCMA.Density.Lower 0 (InteriorCMA.root f) L := by
    intro φ hφ ht hnn
    have hc : HasCompactSupport φ := (isCompact_closedBall (0:X) 2).of_isClosed_subset
      (isClosed_tsupport φ) (ht.trans ball_subset_closedBall)
    exact hl φ hφ hc ht hnn
  obtain ⟨hd,hb⟩ := h 0 u f hu hp hsize hmeas hf hfloor hlow hav
  refine ⟨hd,hb,?_⟩
  have ht : holderSeminormOn (fderiv ℝ u) B₁ 1 ≤ ENNReal.ofReal C :=
    (le_add_left le_rfl).trans hb
  intro x hx y hy
  simpa only [Real.rpow_one] using (holderSeminormOn_le_iff zero_le_one hC.le).mp ht x hx y hy

#print axioms theorem_1_2
#check theorem_1_2

end PaperExample
