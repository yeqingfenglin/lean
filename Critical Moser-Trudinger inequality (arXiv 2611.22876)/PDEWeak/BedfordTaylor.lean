import KEBall.BedfordTaylorMonotone
import KEBall.BedfordTaylorDomination
import KEBall.BedfordTaylorSmoothCriterion
import PDEWeak.SmoothTestDef

/-! # The weak determinant equation and local comparison

The factor n! / π^n converts the coordinate determinant to the measure
in PshLines. No mass bound on the entire open set is required.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ComplexOrder ENNReal Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
open KEBall.BedfordTaylor
noncomputable section
namespace PDEWeak

variable {n : ℕ} {Ω V : Opens (ComplexModel n)} {u f g : ComplexModel n → ℝ}
  {x o : ComplexModel n} {r : ℝ}

def determinantMeasure (Ω : Opens (ComplexModel n)) (f : ComplexModel n → ℝ) :
    Measure (ComplexModel n) :=
  (volume.restrict (Ω : Set (ComplexModel n))).withDensity
    (fun z => ENNReal.ofReal ((n.factorial : ℝ) / Real.pi ^ n * f z))

/-- The Bedford–Taylor equation det(uᵢⱼ̄) = f on an open set. -/
structure BTSolution (Ω : Opens (ComplexModel n)) (u f : ComplexModel n → ℝ) : Prop where
  nonnegative : ∀ᵐ z ∂volume.restrict (Ω : Set (ComplexModel n)), 0 ≤ f z
  measurable : AEMeasurable f (volume.restrict (Ω : Set (ComplexModel n)))
  equation : IsLocalBedfordTaylorMeasure Ω u (determinantMeasure Ω f)

theorem BTSolution.top_eq (h : BTSolution Ω u f) :
    topMeasure h.equation.1 = determinantMeasure Ω f :=
  isLocalBedfordTaylorMeasure_unique (isLocalBedfordTaylorMeasure_top h.equation.1) h.equation

theorem BTSolution.congr_ae (h : BTSolution Ω u f)
    (he : f =ᵐ[volume.restrict (Ω : Set (ComplexModel n))] g) : BTSolution Ω u g := by
  have hm : determinantMeasure Ω f = determinantMeasure Ω g := by
    apply withDensity_congr_ae
    filter_upwards [he] with z hz
    simp only [hz]
  refine ⟨?_, h.measurable.congr he, hm ▸ h.equation⟩
  filter_upwards [he, h.nonnegative] with z hz hz0
  exact hz ▸ hz0

theorem BTSolution.restrict (h : BTSolution Ω u f) (hV : V ≤ Ω) : BTSolution V u f := by
  have hl : volume.restrict (V : Set (ComplexModel n)) ≤
      volume.restrict (Ω : Set (ComplexModel n)) := Measure.restrict_mono hV le_rfl
  refine ⟨ae_mono hl h.nonnegative, h.measurable.mono_measure hl, ?_⟩
  have hm : topMeasure (IsLocallyBoundedPshOn.mono h.equation.1 hV) = determinantMeasure V f := by
    rw [← topMeasure_restrict h.equation.1 hV, h.top_eq, determinantMeasure,
      restrict_withDensity V.isOpen.measurableSet, Measure.restrict_restrict_of_subset hV]
    rfl
  rw [← hm]
  exact isLocalBedfordTaylorMeasure_top _

/-- Check the normalization against the classical Hessian. -/
theorem BTSolution.of_smooth (hu : IsSmoothPshOn Ω u) :
    BTSolution Ω u (fun z => (complexHessian u z).det.re) := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    exact (Complex.nonneg_iff.mp (hu.2.2 z hz).det_nonneg).1
  · have hc := (continuousOn_smoothDensity hu.1).div_const ((n.factorial : ℝ) / Real.pi ^ n)
    apply ContinuousOn.aemeasurable _ Ω.isOpen.measurableSet
    apply hc.congr
    intro z _
    exact (mul_div_cancel_left₀ _ (by positivity : (n.factorial : ℝ) / Real.pi ^ n ≠ 0)).symm
  · change IsLocalBedfordTaylorMeasure Ω u (smoothMeasure Ω u hu)
    rw [← topMeasure_eq_smoothMeasure hu]
    exact isLocalBedfordTaylorMeasure_top _

/-- Only local finiteness of the solution measure is used. A non-strict
determinant inequality almost everywhere suffices on the interior. -/
theorem BTSolution.compare_ball (h : BTSolution Ω u f) (hn : 0 < n)
    (hu : ContinuousOn u Ω) (hsub : closedBall x r ⊆ Ω)
    {ψ : ComplexModel n → ℝ} (hc : ContDiff ℝ ∞ ψ)
    (hpos : ∀ z ∈ ball x r, (complexHessian ψ z).PosSemidef)
    (hdet : ∀ᵐ z ∂volume.restrict (ball x r), f z ≤ (complexHessian ψ z).det.re)
    (hb : ∀ z ∈ sphere x r, ψ z ≤ u z) : ∀ z ∈ ball x r, ψ z ≤ u z := by
  let B : Opens (ComplexModel n) := ⟨ball x r, isOpen_ball⟩
  have hB : B ≤ Ω := ball_subset_closedBall.trans hsub
  have hψ : IsSmoothPshOn B ψ := isSmoothPshOn_of_coordinateHessian hc.contDiffOn hpos
  let huB := IsLocallyBoundedPshOn.mono h.equation.1 hB
  apply le_of_topMeasure_le hn huB (isLocallyBoundedPshOn_of_isSmoothPshOn hψ)
  · rw [← topMeasure_restrict h.equation.1 hB, Measure.restrict_apply_univ]
    exact (measure_mono (show (B : Set (ComplexModel n)) ⊆ closedBall x r from
      ball_subset_closedBall)).trans_lt (topMeasure_finite_on_compact h.equation.1
        (isCompact_closedBall x r) hsub)
  · rw [(h.restrict hB).top_eq, topMeasure_eq_smoothMeasure hψ]
    apply withDensity_mono
    filter_upwards [hdet] with z hz
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hz (by positivity))
  · refine ⟨(r + ‖x‖)^2, fun z hz => ?_⟩
    have hzx : ‖z‖ ≤ r + ‖x‖ := by
      simpa using (dist_triangle z x 0).trans (add_le_add
        (mem_ball.mp (show z ∈ ball x r from hz)).le (le_refl (dist x 0)))
    exact pow_le_pow_left₀ (norm_nonneg z) hzx 2
  · intro ε hε
    let W := (Ω : Set (ComplexModel n)) ∩ (fun z => ψ z - u z) ⁻¹' Iio ε
    have ho : IsOpen W := (hc.continuous.continuousOn.sub hu).isOpen_inter_preimage
      Ω.isOpen isOpen_Iio
    refine ⟨closedBall x r \ W, (isCompact_closedBall x r).diff ho, ?_, ?_⟩
    · intro z hz
      apply mem_ball.mpr
      apply lt_of_le_of_ne (mem_closedBall.mp hz.1)
      intro heq
      exact hz.2 ⟨hsub hz.1, (sub_nonpos.mpr (hb z (mem_sphere.mpr heq))).trans_lt hε⟩
    · intro z hz
      have hw : z ∈ W := by
        by_contra hh
        exact hz.2 ⟨ball_subset_closedBall hz.1, hh⟩
      have hl : ψ z - u z < ε := hw.2
      linarith

theorem BTSolution.smoothComparison (h : BTSolution Ω u f) (hn : 0 < n)
    (hu : ContinuousOn u Ω) (ho : ball o 1 ⊆ Ω) : SmoothComparison o u f := by
  intro x r hr hsub ψ hc hd hb
  apply h.compare_ball hn hu (hsub.trans ho) hc
    (fun z hz => (hd z (ball_subset_closedBall hz)).1.posSemidef) _ hb x (mem_ball_self hr)
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  exact (hd z (ball_subset_closedBall hz)).2.le

end PDEWeak
