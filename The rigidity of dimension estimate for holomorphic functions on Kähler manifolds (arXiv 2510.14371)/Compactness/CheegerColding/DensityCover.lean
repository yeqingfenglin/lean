import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Diameter covers from ball density estimates

This argument applies to arbitrary sets, including nonmeasurable
exceptional sets. The factor 8 comes from the diameter of a fourfold
enlargement of a disjoint subfamily. We keep mathlib's unnormalized
Hausdorff measure explicit throughout the comparison.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open Measure

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} {s U : Set Y} {C : ℝ≥0∞} {n : ℕ}

theorem hausdorff_of_fine_balls [SecondCountableTopology Y]
    (h : ∀ x ∈ s, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r ≤ ε ∧ ball x r ⊆ U ∧
      ENNReal.ofReal r ^ n ≤ C * μ (ball x r)) :
    μH[(n:ℝ)] s ≤ (8^n*C) * μ U := by
  classical
  let e (j : ℕ) := 1 / ((j : ℝ)+1)
  have he (j : ℕ) : 0 < e j := by unfold e; positivity
  choose! r hr₀ hr hsub hle using fun j x hx => h x hx (e j) (he j)
  choose u hu hdisj hcov using fun j =>
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball s id (r j) (e j) (hr j)
      4 (by norm_num)
  have hct (j : ℕ) : (u j).Countable := (hdisj j).countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun x hx => nonempty_ball.mpr (hr₀ j x (hu j hx)))
  let _ : ∀ j, Countable (u j) := fun j => (hct j).to_subtype
  let t (j : ℕ) (x : u j) := ball x.val (4 * r j x.val)
  have hdiam (j : ℕ) (x : u j) : ediam (t j x) ≤ ENNReal.ofReal (8*r j x.val) := by
    apply ediam_le
    intro a ha b hb
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    linarith only [mem_ball.mp ha,mem_ball.mp hb,dist_triangle a x.val b,dist_comm x.val b]
  let d (j : ℕ) := ENNReal.ofReal (8*e j)
  have hd : Tendsto d atTop (𝓝 0) := by
    have ht : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [d,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht.const_mul 8)
  have hsize (j : ℕ) (x : u j) : ediam (t j x) ≤ d j :=
    (hdiam j x).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hr j _ (hu j x.property)) (by norm_num)))
  have hcover (j : ℕ) : s ⊆ ⋃ x, t j x := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := hcov j y hy
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hxy (mem_ball_self (hr₀ j y hy))⟩
  refine (hausdorffMeasure_le_liminf_tsum n s d hd t (Eventually.of_forall hsize)
    (Eventually.of_forall hcover)).trans (liminf_le_of_frequently_le
      (Eventually.frequently (Eventually.of_forall fun j => ?_)))
  have hsum : (∑' x : u j, μ (ball x.val (r j x.val))) ≤ μ U := by
    have heq := measure_biUnion (μ := μ) (hct j) (hdisj j) (fun _ _ => measurableSet_ball)
    refine heq.ge.trans (measure_mono ?_)
    exact iUnion₂_subset fun x hx => hsub j x (hu j hx)
  refine le_trans ?_ (mul_le_mul_right hsum (8^n*C))
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro x
  have hx := hu j x.property
  rw [ENNReal.rpow_natCast]
  apply (pow_le_pow_left' (hdiam j x) n).trans
  rw [ENNReal.ofReal_mul (by norm_num),mul_pow,mul_assoc]
  norm_num
  exact mul_le_mul_right (hle j x.val hx) _

theorem hausdorff_le_of_ball_lower [SecondCountableTopology Y] [μ.OuterRegular]
    (hc : 0 < C) (hc' : C ≠ ⊤)
    (h : ∀ x ∈ s, ∀ r : ℝ, 0 < r → r ≤ 1 → ENNReal.ofReal r ^ n ≤ C * μ (ball x r)) :
    μH[(n:ℝ)] s ≤ (8^n*C) * μ s := by
  have hp : (8:ℝ≥0∞)^n*C ≠ 0 := by positivity
  have hf : (8:ℝ≥0∞)^n*C ≠ ⊤ := ENNReal.mul_ne_top (by finiteness) hc'
  rw [s.measure_eq_iInf_isOpen μ]
  simp only [ENNReal.mul_iInf_of_ne hp hf,le_iInf_iff]
  intro U hsub hU
  apply hausdorff_of_fine_balls
  intro x hx ε hε
  obtain ⟨r,hr,hxU⟩ := Metric.isOpen_iff.mp hU x (hsub hx)
  have hmin := lt_min hr (lt_min hε zero_lt_one)
  exact ⟨min r (min ε 1),hmin,(min_le_right _ _).trans (min_le_left _ _),
    (ball_subset_ball (min_le_left _ _)).trans hxU,
    h x hx _ hmin ((min_le_right _ _).trans (min_le_right _ _))⟩

/-- Upper ball growth gives the opposite domination, by applying the
definition of Hausdorff measure to all sufficiently small sets. -/
theorem le_hausdorff_of_ball_upper (hc : 0 < C) (hc' : C ≠ ⊤)
    (h : ∀ x : Y, ∀ r : ℝ, 0 < r → r ≤ 1 → μ (ball x r) ≤ C * ENNReal.ofReal r ^ n) :
    μ ≤ C • μH[(n:ℝ)] := by
  have hdom : C⁻¹ • μ ≤ μH[(n:ℝ)] := by
    refine le_hausdorffMeasure _ _ (ENNReal.ofReal (1/2)) (by positivity) ?_
    intro t ht
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_le_iff hc.ne' hc',ENNReal.rpow_natCast]
    rcases t.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simp
    let d := (ediam t).toReal
    have hd : d ≤ 1/2 := ENNReal.toReal_le_of_le_ofReal (by norm_num) ht
    have hf : ediam t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
    have hlim : Tendsto (fun a : ℝ => C * ENNReal.ofReal a ^ n)
        (𝓝[>] d) (𝓝 (C * ediam t ^ n)) := by
      have ha : Tendsto ENNReal.ofReal (𝓝[>] d) (𝓝 (ediam t)) := by
        have hd' := ENNReal.continuous_ofReal.continuousAt (x := d)
        rw [ContinuousAt, show ENNReal.ofReal d = ediam t from ENNReal.ofReal_toReal hf] at hd'
        exact hd'.mono_left nhdsWithin_le_nhds
      exact (ENNReal.continuous_const_mul hc').continuousAt.tendsto.comp (ENNReal.Tendsto.pow ha)
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show d < 1 by linarith))] with a hda ha
    have hda' : d < a := hda
    refine (measure_mono ?_).trans (h x a (ENNReal.toReal_nonneg.trans_lt hda') ha.le)
    intro y hy
    apply mem_ball.mpr
    rw [dist_edist]
    exact (ENNReal.toReal_mono hf (edist_le_ediam_of_mem hy hx)).trans_lt hda'
  intro t
  have ht := Measure.le_iff'.mp hdom t
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_le_iff hc.ne' hc'] at ht
  rw [Measure.smul_apply,smul_eq_mul]
  exact ht

end CheegerColding
