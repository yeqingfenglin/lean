import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Radial moments from the volumes of open balls

Integration in the radius variable uses a strict lower endpoint.
This formula needs no assumption on the mass of a sphere.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

section Moment

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (o : X) {R : ℝ}

theorem integrableOn_dist_pow (R : ℝ) (a : ℕ) :
    IntegrableOn (fun x => dist o x ^ a) (ball o R) μ :=
  (((continuous_const.dist continuous_id).pow a).continuousOn.integrableOn_compact
    (isCompact_closedBall o R)).mono_set ball_subset_closedBall

theorem integral_dist_pow_succ (R : ℝ) (a : ℕ) :
    (∫ x in ball o R, dist o x ^ (a+1) ∂μ) = μ.real (ball o R)*R^(a+1) -
      ((a:ℝ)+1) * ∫ t in Ioc 0 R, t^a * μ.real (ball o t) := by
  let f := fun x : X => fun t : ℝ => (ball o t).indicator (fun _ => t^a) x
  let ν := μ.restrict (ball o R)
  let ρ : Measure ℝ := volume.restrict (Ioc 0 R)
  let _ : IsFiniteMeasure ν := ⟨by
    unfold ν
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hi : Integrable (Function.uncurry f) (ν.prod ρ) := by
    have ht : Integrable (fun t : ℝ => t ^ a) ρ :=
      ((continuous_id.pow a).continuousOn.integrableOn_compact
        (isCompact_Icc (a := (0:ℝ)) (b := R))).mono_set Ioc_subset_Icc_self
    have hm : MeasurableSet {p : X × ℝ | dist p.1 o < p.2} :=
      measurableSet_lt (measurable_fst.dist measurable_const) measurable_snd
    exact (ht.comp_snd ν).indicator hm
  have he (x : X) (hx : x ∈ ball o R) :
      (∫ t in Ioc 0 R, f x t) = (R^(a+1)-dist o x ^ (a+1))/((a:ℝ)+1) := by
    have hf : f x = (Ioi (dist o x)).indicator (fun t => t^a) := by
      ext t
      simp only [f,Set.indicator,mem_ball,mem_Ioi,dist_comm x o]
    have hi' : Ioc 0 R ∩ Ioi (dist o x) = Ioc (dist o x) R := by
      ext t
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨dist_nonneg.trans_lt h.1,h.2⟩,h.1⟩⟩
    have hr : dist o x < R := by rw [dist_comm]; exact mem_ball.mp hx
    rw [hf,setIntegral_indicator measurableSet_Ioi,hi',
      ← intervalIntegral.integral_of_le hr.le,integral_pow]
  have ht (t : ℝ) (h : t ∈ Ioc 0 R) :
      (∫ x in ball o R, f x t ∂μ) = t^a * μ.real (ball o t) := by
    unfold f
    rw [setIntegral_indicator measurableSet_ball,
      inter_eq_self_of_subset_right (ball_subset_ball h.2),setIntegral_const,smul_eq_mul,mul_comm]
  have hs := integral_integral_swap hi
  change (∫ x in ball o R, ∫ t in Ioc 0 R, f x t ∂volume ∂μ) =
    (∫ t in Ioc 0 R, ∫ x in ball o R, f x t ∂μ) at hs
  have ha : IntegrableOn (fun _ : X => R^(a+1)) (ball o R) μ :=
    integrableOn_const measure_ball_lt_top.ne
  rw [setIntegral_congr_fun measurableSet_ball he,setIntegral_congr_fun measurableSet_Ioc ht,
    integral_div,integral_sub ha (integrableOn_dist_pow μ o R (a+1)),
    setIntegral_const,smul_eq_mul,div_eq_iff (by positivity)] at hs
  linarith only [hs]

end Moment

end CheegerColding