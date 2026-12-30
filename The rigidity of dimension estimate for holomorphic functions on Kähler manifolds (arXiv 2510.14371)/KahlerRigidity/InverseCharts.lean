import KahlerRigidity.HolomorphicFlowAtlas
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Recovering the differentiability of the inverse complex charts

Surjectivity of the real coordinate differential in matching dimensions
makes the transition from a real chart to a complex chart invertible at
its center. Its continuous local inverse therefore has a real derivative.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open PoincareMT Filter Set
open scoped Manifold ContDiff Topology

namespace KahlerRigidity.ParallelTranslation

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}
  [ChartedSpace (Fin n → ℂ) X]

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "C" => (Fin n → ℂ)
local notation "I₀" => (𝓡 m)
local notation "R" => 𝓘(ℝ, C)

/-- Full rank of the real coordinate differentials suffices for inverse
chart regularity. No differentiability of the inverse is assumed. -/
theorem realInverseCharts_of_surjective (K : Liu.ParallelComplexStructure D)
    (ha : K.AtlasCompatible n) (hdim : m = 2*n)
    (hs : ∀ p : X, Function.Surjective (mvfderiv I₀ (chartAt C p) p)) :
    RealInverseCharts m n X := by
  intro x c
  let d := extChartAt I₀ x
  let F : E → C := c ∘ d.symm
  let G : C → E := d ∘ c.symm
  have hx : x ∈ c.source := mem_chart_source _ _
  have hy : c x ∈ c.target := c.map_source hx
  have hd : x ∈ d.source := mem_extChartAt_source _
  have h₀ := c.left_inv hx
  have h₁ : d.symm (d x) = x := extChartAt_to_inv x
  have h₂ : G (c x) = d x := congrArg d h₀
  have hc := c.continuousAt_symm hy
  have hG : ContinuousAt G (c x) := by
    have hh : ContinuousAt d (c.symm (c x)) := by
      rw [h₀]
      exact continuousAt_extChartAt' hd
    exact hh.comp hc
  have hf : MDifferentiableAt I₀ R c (d.symm (d x)) := by
    rw [h₁]
    exact (ha x).1.mdifferentiableAt (by simp)
  have hi : MDifferentiableAt I₀ I₀ d.symm (d x) :=
    ((contMDiffWithinAt_extChartAt_symm_target (I := I₀) (n := ∞) x
      (mem_extChartAt_target x)).contMDiffAt (extChartAt_target_mem_nhds x)).mdifferentiableAt
        (by simp)
  have hid : mfderiv I₀ I₀ d.symm (d x) = ContinuousLinearMap.id ℝ _ := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      (mfderivWithin_range_extChartAt_symm (I := I₀) (x := x))
  have hF : DifferentiableAt ℝ F (d x) := (hf.comp (d x) hi).differentiableAt
  have he := mfderiv_comp (d x) hf hi
  rw [hid, ContinuousLinearMap.comp_id, mfderiv_eq_fderiv] at he
  have he' : fderiv ℝ F (d x) = (show E →L[ℝ] C from mvfderiv I₀ c x) := by
    change fderiv ℝ F (d x) = (show E →L[ℝ] C from mvfderiv I₀ c (d.symm (d x))) at he
    rwa [h₁] at he
  have hsur : Function.Surjective (fderiv ℝ F (d x)).toLinearMap := by
    rw [he']
    exact hs x
  have hfin : Module.finrank ℝ E = Module.finrank ℝ C := by
    rw [finrank_euclideanSpace, Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex, hdim, mul_comm]
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsur
  let L := (LinearEquiv.ofBijective (fderiv ℝ F (d x)).toLinearMap
    ⟨hinj,hsur⟩).toContinuousLinearEquiv
  have hL : HasFDerivAt F (L : E →L[ℝ] C) (G (c x)) := by
    rw [h₂]
    exact hF.hasFDerivAt
  have hleft : ∀ᶠ y in 𝓝 (c x), F (G y) = y := by
    have hm : d.source ∈ 𝓝 (c.symm (c x)) := by
      rw [h₀]
      exact (isOpen_extChartAt_source _).mem_nhds hd
    filter_upwards [c.open_target.mem_nhds hy, hc.preimage_mem_nhds hm] with y h h'
    change c (d.symm (d (c.symm y))) = y
    rw [d.left_inv h', c.right_inv h]
  have ht := (HasFDerivAt.of_local_left_inverse hG hL hleft).differentiableAt
  refine mdifferentiableAt_iff_target.mpr ⟨hc, ?_⟩
  rw [h₀]
  exact ht.mdifferentiableAt

end KahlerRigidity.ParallelTranslation
