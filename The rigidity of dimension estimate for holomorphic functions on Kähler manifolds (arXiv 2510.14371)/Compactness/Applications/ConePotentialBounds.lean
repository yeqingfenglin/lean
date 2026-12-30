import Applications.ConePotentialExcess
import Applications.ConePotentialSubharmonic

/-!
# Mean bounds for both errors in a radial potential
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle ENNReal InnerProductSpace

namespace CheegerColding.ConePotential

open KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m : ℕ} {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

variable {u : X → ℝ} {ε : ℝ}

open GradientEstimate

variable {p : X} {S C : ℝ}

theorem regularizedError_mean (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u) (hε : 0 < ε)
    (h : MeanBound g.volumeMeasure (ball p S) (hessianError D u) ε) :
    MeanBound g.volumeMeasure (ball p S) (fun x => regularizedError K ε u x ^ 2) (5*ε) := by
  let _ := g.volumeMeasure_isLocallyFinite
  have hh := (MeanBound.const (μ:=g.volumeMeasure) (S:=ball p S)
    measure_ball_lt_top.ne ε).add (h.mul (by norm_num : 0 ≤ (4:ℝ)))
  refine (hh.mono measurableSet_ball
    (integrable_ball_of_continuous ((regularizedError_smooth K hu hε).continuous.pow 2) p S)
    ?_).weaken (by linarith)
  intro x _
  change regularizedError K ε u x ^ 2 ≤ ε + 4 * hessianError D u x
  rw [regularizedError_sq K hε]
  exact add_le_add_right (complexEnergy_le K u x) _

variable (D : LeviCivitaData g)

/-- The squared error of the squared norm is controlled by the
squared error of the norm, using the coarse gradient bound. -/
theorem energy_mean (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u)
    (hg : ∀ x ∈ ball p S, g.tangentNorm x (D.gradient u x) ≤ C*S)
    (h : MeanBound g.volumeMeasure (ball p S)
      (fun x => (g.tangentNorm x (D.gradient u x) - dist p x)^2) (S^2*ε)) :
    MeanBound g.volumeMeasure (ball p S) (fun x => (energy D u x - dist p x ^ 2)^2)
      ((C+1)^2 * ε * S^4) := by
  let _ := g.volumeMeasure_isLocallyFinite
  have hh := h.mul (sq_nonneg ((C+1)*S))
  have hi := integrable_ball_of_continuous (ν:=g.volumeMeasure)
    (((smooth_energy D hu).continuous.sub (((continuous_const : Continuous (fun _ : X => p)).dist continuous_id).pow 2)).pow 2) p S
  refine (hh.mono measurableSet_ball hi ?_).weaken (le_of_eq (by ring))
  intro x hx
  have he : energy D u x = (g.tangentNorm x (D.gradient u x))^2 :=
    (Real.sq_sqrt (energy_nonneg D u x)).symm
  have hd : dist p x ≤ S := (dist_comm _ _).trans_le (mem_ball.mp hx).le
  have hn : 0 ≤ g.tangentNorm x (D.gradient u x) := Real.sqrt_nonneg _
  change (energy D u x - dist p x ^ 2)^2 ≤ ((C+1)*S)^2 *
    (g.tangentNorm x (D.gradient u x) - dist p x)^2
  rw [he,sq_sub_sq,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (add_nonneg hn dist_nonneg) (by linarith only [hg x hx,hd]) 2)
    (sq_nonneg _)

theorem positive_excess_mean (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u)
    (hS : 0 < S) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hv : ∀ x ∈ ball p S, |u x - (dist p x)^2/2| ≤ ε*S^2)
    (h : MeanBound g.volumeMeasure (ball p S)
      (fun x => (energy D u x - dist p x ^ 2)^2) ((C+1)^2 * ε * S^4)) :
    MeanBound g.volumeMeasure (ball p S)
      (fun x => (positivePart (ε*S^2) (excess D u x))^2)
      ((8*(C+1)^2 + 34) * ε * S^4) := by
  let _ := g.volumeMeasure_isLocallyFinite
  have hh := (h.mul (by norm_num : (0:ℝ) ≤ 8)).add
    (MeanBound.const measure_ball_lt_top.ne (34*(ε*S^2)^2))
  have hw := (positivePart_smooth (by positivity : 0 < ε*S^2)).contMDiff.comp (excess_smooth D hu)
  refine (hh.mono measurableSet_ball (integrable_ball_of_continuous (hw.continuous.pow 2) p S)
    ?_).weaken ?_
  · intro x hx
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hv x hx) 2
    rw [sq_abs] at h₁
    refine (positivePart_sq _ _).trans ?_
    unfold excess
    linarith only [h₁,sq_nonneg ((energy D u x - dist p x ^ 2) + 2*(u x - dist p x ^ 2 / 2))]
  · have h₁ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hε.le hε') (pow_nonneg hS.le 4)
    linarith only [h₁]

theorem energy_abs_mean (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u) (hS : 0 < S) (hε : 0 < ε)
    (h : MeanBound g.volumeMeasure (ball p S)
      (fun x => (energy D u x - dist p x ^ 2)^2) ((C+1)^2 * ε^2 * S^4)) :
    MeanBound g.volumeMeasure (ball p S)
      (fun x => |energy D u x - dist p x ^ 2|) (((C+1)^2 + 1) * ε * S^2) := by
  let _ := g.volumeMeasure_isLocallyFinite
  have hh := (h.mul (by positivity : 0 ≤ (ε*S^2)⁻¹)).add
    (MeanBound.const measure_ball_lt_top.ne (ε*S^2))
  have hi := integrable_ball_of_continuous (ν:=g.volumeMeasure)
    (((smooth_energy D hu).continuous.sub (((continuous_const : Continuous (fun _ : X => p)).dist continuous_id).pow 2)).abs) p S
  refine (hh.mono measurableSet_ball hi ?_).weaken (le_of_eq (by field_simp))
  intro x _
  let t := energy D u x - dist p x ^ 2
  change |t| ≤ (ε*S^2)⁻¹ * t^2 + ε*S^2
  field_simp
  have h₁ := sq_nonneg (|t| - ε*S^2)
  rw [sub_sq,sq_abs] at h₁
  linarith only [h₁,sq_nonneg t,sq_nonneg (ε*S^2)]

end CheegerColding.ConePotential
