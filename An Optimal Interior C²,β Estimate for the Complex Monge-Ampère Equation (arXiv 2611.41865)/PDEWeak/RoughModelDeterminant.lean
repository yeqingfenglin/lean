import PDEWeak.RoughModelCoefficient
import PDEWeak.RoughModelGradient
import PDEWeak.RoughTheorem

/-!
# Bedford–Taylor equation for the logarithmic model

Use the decreasing smooth potentials directly. The uniform determinant
bound gives convergence of measures, with no regularity assumption on
the target density at the coordinate hyperplane.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
open Filter Metric Set MeasureTheory TopologicalSpace Laplacian
open scoped Topology ContDiff ENNReal ComplexOrder
open PshLines PshLines.FirstPass.MongeAmpere InteriorCMA InteriorCMA.Density
noncomputable section
namespace PDEWeak.RoughModel
variable {r t ε : ℝ} {z : Space}

open KEBall.BedfordTaylor

theorem decreasing :
    IsDecreasingApproximation (interiorBall (0:Space)) solution
      (fun j => smoothPotential (step j)) := by
  refine ⟨?_,fun _ hz => potential_anti hz,fun _ hz => potential_limit hz⟩
  intro j
  apply isSmoothPshOn_of_coordinateHessian
  · exact fun z hz => (smooth_potential hz j).contDiffWithinAt
  exact fun z hz => potential_psd hz j

theorem solution_psh :
    PlurisubharmonicOn (fun z => (solution z : EReal)) (ball 0 2) := by
  let v (j : ℕ) (z : Space) : EReal := smoothPotential (step j) z
  have ha (z : Space) (hz : z ∈ ball 0 2) : Antitone (fun j => v j z) :=
    fun _ _ hij => EReal.coe_le_coe_iff.mpr (potential_anti hz hij)
  have hg : PlurisubharmonicOn (fun z => ⨅ j, v j z) (ball 0 2) :=
    DiscPshOn.plurisubharmonicOn_iInf_of_antitone isOpen_ball
      (fun j => (decreasing.1 j).2.1.discPshOn) ha
  intro z hz
  apply (hg z hz).congr
  filter_upwards [isOpen_ball.mem_nhds hz] with y hy
  exact iInf_eq_of_tendsto (ha y hy) (EReal.tendsto_coe.mpr (potential_limit hy))

theorem solution_bt : BTSolution (interiorBall (0:Space)) solution density := by
  have hp := locally_bounded_psh (Ω := interiorBall (0:Space))
    solution_initial.1.continuousOn solution_psh
  refine ⟨?_,density_integrable.aemeasurable,(local_measure_iff_top_measure hp).mpr ?_⟩
  · filter_upwards [ae_restrict_mem (measurableSet_ball (x := (0:Space)) (ε := 2))]
      with z hz using zero_le_one.trans (density_range hz).1
  let c := (Nat.factorial 2 : ℝ) / Real.pi^2
  have hc : 0 < c := by unfold c; positivity
  have hb (j : ℕ) (y : Space) (hy : y ∈ interiorBall (0:Space)) :
      |smoothDensity (smoothPotential (step j)) y| ≤ c*6 := by
    rw [abs_of_nonneg (smoothDensity_nonneg (potential_psd hy j)), smoothDensity,
      potential_det hy]
    apply mul_le_mul_of_nonneg_left _ hc.le
    linarith [(coefficient_range hy j).2]
  have hd : ∀ᵐ y ∂volume.restrict (ball (0:Space) 2),
      Tendsto (fun j => smoothDensity (smoothPotential (step j)) y)
        atTop (𝓝 (c*density y)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    refine ((coefficient_limit hy).const_mul c).congr fun j => ?_
    rw [smoothDensity,potential_det hy]
  exact topMeasure_eq_withDensity_of_smoothDensity_limit hp decreasing hb hd

theorem solution_measure :
    HasDeterminantDensity (locally_bounded_psh (Ω := interiorBall (0:Space))
      solution_initial.1.continuousOn solution_psh) density :=
  (btSolution_iff_determinant_density _ density_integrable).mp solution_bt

end PDEWeak.RoughModel
