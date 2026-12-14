import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith

/-!
# Local translation invariance determines ratios of integrals

Translate the product of two compactly supported tests, with one of
the factors shifted in the opposite direction. The difference vanishes
outside a bounded set of translations. Integrating in the translation
parameter and applying Fubini gives the ratio identity without dividing
by either test integral.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding.BlowDown

open Filter MeasureTheory Metric
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin k)

private theorem bound_of_support {L : ℝ} (hL : 0 < L)
    {F : E → ℝ} (hF : Continuous F) (sF : tsupport F ⊆ ball 0 L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖F z‖ ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : E) L).exists_bound_of_continuousOn
    hF.continuousOn
  have hp := (norm_nonneg _).trans (hM 0 (mem_closedBall_self hL.le))
  refine ⟨M, hp, fun z => ?_⟩
  by_cases hz : F z = 0
  · simpa only [hz, norm_zero] using hp
  · exact hM z (ball_subset_closedBall (sF (subset_closure hz)))

private def difference (F G : E → ℝ) (z t : E) : ℝ :=
  G (z+t) * F z - G z * F (z-t)

private theorem outside_difference {L : ℝ} {F G : E → ℝ}
    (sF : tsupport F ⊆ ball 0 L) (sG : tsupport G ⊆ ball 0 L)
    (z t : E) (ht : t ∉ ball 0 (2*L)) : difference F G z t = 0 := by
  have small {H : E → ℝ} (hs : tsupport H ⊆ ball 0 L) {a : E} (ha : H a ≠ 0) :
      ‖a‖ < L := by simpa only [mem_ball, dist_zero_right] using hs (subset_closure ha)
  have zero (a b : E) (hab : a - b = t) : G a * F b = 0 := by
    by_contra h
    have hu := norm_sub_le a b
    rw [hab] at hu
    apply ht
    rw [mem_ball, dist_zero_right]
    linarith only [hu, small sG (left_ne_zero_of_mul h), small sF (right_ne_zero_of_mul h)]
  rw [difference, zero _ _ (add_sub_cancel_left z t), zero _ _ (sub_sub_cancel z t), sub_zero]

private theorem difference_integral {F G : E → ℝ}
    (hF : Integrable F volume) (hG : Integrable G volume) (z : E) :
    (∫ t, difference F G z t) = F z * (∫ t, G t) - G z * (∫ t, F t) := by
  unfold difference
  rw [integral_sub ((hG.comp_add_left z).mul_const _) ((hF.comp_sub_left z).const_mul _),
    integral_mul_const, integral_const_mul, integral_add_left_eq_self,
    integral_sub_left_eq_self, mul_comm (∫ t, G t)]

/-- Asymptotic invariance under every fixed admissible local translation
forces proportionality to Euclidean volume on nonnegative tests. -/
theorem integral_proportional (ν : ℕ → Measure X) (a : ℕ → X → E)
    (ha : ∀ i, Measurable (a i)) (C L : ℝ) (hL : 0 < L)
    (hfin : ∀ i, ν i Set.univ ≠ ⊤) (hb : ∀ i, (ν i).real Set.univ ≤ C)
    (htrans : ∀ (f : E → ℝ) (t : E), Continuous f → (∀ z, 0 ≤ f z) →
      tsupport f ⊆ ball 0 L → tsupport (fun z => f (z+t)) ⊆ ball 0 L →
      Tendsto (fun i => (∫ y, f (a i y + t) ∂ν i) - ∫ y, f (a i y) ∂ν i) atTop (𝓝 0))
    (F G : E → ℝ) (hF : Continuous F) (hG : Continuous G)
    (pF : ∀ z, 0 ≤ F z) (pG : ∀ z, 0 ≤ G z)
    (sF : tsupport F ⊆ ball 0 L) (sG : tsupport G ⊆ ball 0 L) :
    Tendsto (fun i => (∫ y, F (a i y) ∂ν i) * (∫ z, G z) -
      (∫ y, G (a i y) ∂ν i) * (∫ z, F z)) atTop (𝓝 0) := by
  let _ : ∀ i, IsFiniteMeasure (ν i) := fun i => ⟨(hfin i).lt_top⟩
  obtain ⟨M,hM,hMF⟩ := bound_of_support hL hF sF
  obtain ⟨N,hN,hNG⟩ := bound_of_support hL hG sG
  have hiF : Integrable F volume := hF.integrable_of_hasCompactSupport
    ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (sF.trans ball_subset_closedBall))
  have hiG : Integrable G volume := hG.integrable_of_hasCompactSupport
    ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (sG.trans ball_subset_closedBall))
  have hiF' (i : ℕ) : Integrable (fun y => F (a i y)) (ν i) :=
    Integrable.of_bound (hF.measurable.comp (ha i)).aestronglyMeasurable M
      (Eventually.of_forall fun _ => hMF _)
  have hiG' (i : ℕ) : Integrable (fun y => G (a i y)) (ν i) :=
    Integrable.of_bound (hG.measurable.comp (ha i)).aestronglyMeasurable N
      (Eventually.of_forall fun _ => hNG _)
  have hprod (x y : E) : ‖G x * F y‖ ≤ N*M := by
    rw [norm_mul]
    exact mul_le_mul (hNG _) (hMF _) (norm_nonneg _) hN
  let B := (ball (0 : E) (2*L)).indicator fun _ => N*M + N*M
  have hint : Integrable B volume :=
    (integrableOn_const measure_ball_ne_top).integrable_indicator measurableSet_ball
  have hB (z t : E) : ‖difference F G z t‖ ≤ B t := by
    by_cases ht : t ∈ ball 0 (2*L)
    · rw [show B t = _ from Set.indicator_of_mem ht _, difference]
      exact (norm_sub_le ..).trans (add_le_add (hprod _ _) (hprod _ _))
    · rw [show B t = 0 from Set.indicator_of_notMem ht _, outside_difference sF sG z t ht, norm_zero]
  let H := fun (i : ℕ) (y : X) (t : E) => difference F G (a i y) t
  have hi (i : ℕ) : Integrable (Function.uncurry (H i)) ((ν i).prod volume) := by
    refine (hint.comp_snd (ν i)).mono' ?_ (Eventually.of_forall fun u => hB _ _)
    apply Measurable.aestronglyMeasurable
    unfold Function.uncurry H difference
    fun_prop
  have hlim (t : E) : Tendsto (fun i => ∫ y, H i y t ∂ν i) atTop (𝓝 0) := by
    let f := fun z => G z * F (z-t)
    have hf : Continuous f := hG.mul (hF.comp (continuous_id.sub continuous_const))
    have hst : tsupport (fun z => f (z+t)) ⊆ ball 0 L := by
      simp only [f, add_sub_cancel_right]
      exact tsupport_mul_subset_right.trans sF
    have hl := htrans f t hf (fun z => mul_nonneg (pG _) (pF _))
      (tsupport_mul_subset_left.trans sG) hst
    refine hl.congr' (Eventually.of_forall fun i => ?_)
    have h₁ : Integrable (fun y => f (a i y + t)) (ν i) :=
      Integrable.of_bound (hf.measurable.comp ((ha i).add measurable_const)).aestronglyMeasurable
        (N*M) (Eventually.of_forall fun _ => hprod _ _)
    have h₂ : Integrable (fun y => f (a i y)) (ν i) :=
      Integrable.of_bound (hf.measurable.comp (ha i)).aestronglyMeasurable
        (N*M) (Eventually.of_forall fun _ => hprod _ _)
    rw [← integral_sub h₁ h₂]
    simp only [H, f, difference, add_sub_cancel_right]
  have hdom (i : ℕ) : ∀ᵐ t ∂volume, ‖∫ y, H i y t ∂ν i‖ ≤ B t * C := by
    filter_upwards with t
    refine (norm_integral_le_of_norm_le_const
      (Eventually.of_forall fun y => hB (a i y) t)).trans ?_
    exact mul_le_mul_of_nonneg_left (hb i) ((norm_nonneg _).trans (hB 0 t))
  have ht := tendsto_integral_of_dominated_convergence (fun t => B t * C)
    (F := fun i t => ∫ y, H i y t ∂ν i) (f := fun _ => 0)
    (fun i => (hi i).integral_prod_right.aestronglyMeasurable)
    (hint.mul_const C) hdom (Eventually.of_forall hlim)
  rw [integral_zero] at ht
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  rw [← integral_integral_swap (hi i)]
  simp only [H, difference_integral hiF hiG]
  rw [integral_sub ((hiF' i).mul_const _) ((hiG' i).mul_const _),
    integral_mul_const, integral_mul_const]

end KahlerRigidity.CheegerColding.BlowDown
