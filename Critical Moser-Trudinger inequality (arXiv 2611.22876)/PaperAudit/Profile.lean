import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
The logarithmic inequality for one-dimensional profiles on the half-line.
The normalization corresponds to t = -2 log r on the unit disc.

The finite-interval proof uses the tail of the normalized exponential
as an auxiliary variable. Its entropy primitive is continuous at both
endpoints, so differentiation is only needed in the open interval.
-/
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace PaperAudit

private def entropyPrimitive (s : ℝ) : ℝ :=
  s * Real.log s - (1 - s) * Real.log (1 - s) - s

private lemma entropy_cont : Continuous entropyPrimitive :=
  (Real.continuous_mul_log.sub
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id'))).sub continuous_id'

private lemma entropy_deriv {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    HasDerivAt entropyPrimitive (1 + Real.log (s * (1-s))) s := by
  have h := sub_pos.mpr hs'
  have hd := (Real.hasDerivAt_mul_log hs.ne').sub
    ((Real.hasDerivAt_mul_log h.ne').comp s ((hasDerivAt_id' s).const_sub 1))
  rw [Real.log_mul hs.ne' h.ne']
  rw [show 1 + (Real.log s + Real.log (1-s)) =
    (Real.log s + 1) - (Real.log (1-s) + 1) * (-1) - 1 by ring]
  exact hd.sub (hasDerivAt_id' s)

private lemma profile_deriv_bound {s p : ℝ} (d : ℝ) (hs : 0 < s) (hs' : s < 1)
    (hp : 0 < p) :
    -p * Real.log p + s * (d - 1) - (1 + Real.log (s * (1-s))) * (-p) - d^2/4 ≤ 0 := by
  have h := mul_pos hs (sub_pos.mpr hs')
  have hl := Real.log_le_sub_one_of_pos (div_pos h hp)
  rw [Real.log_div h.ne' hp.ne'] at hl
  have hle := mul_le_mul_of_nonneg_right hl hp.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne'] at hle
  nlinarith only [hle,sq_nonneg (s-d/2)]

private lemma primitive_deriv {f : ℝ → ℝ} (h : Continuous f) (x : ℝ) :
    HasDerivAt (fun t => ∫ y in (0:ℝ)..t, f y) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

private lemma integral_pos {f : ℝ → ℝ} (h : Continuous f) (hp : ∀ x, 0 < f x)
    {a b : ℝ} (hab : a < b) : 0 < ∫ x in a..b, f x :=
  intervalIntegral.integral_pos hab h.continuousOn (fun x _ => (hp x).le)
    ⟨a, left_mem_Icc.mpr hab.le, hp a⟩

/-- The sharp universal additive bound on every finite interval. -/
theorem log_profile_interval {w d : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hw : Continuous w) (hd : Continuous d) (hw0 : w 0 = 0)
    (hder : ∀ t ∈ Ioo 0 L, HasDerivAt w (d t) t) :
    Real.log (∫ t in (0:ℝ)..L, Real.exp (w t - t)) ≤
      1 + (∫ t in (0:ℝ)..L, (d t)^2)/4 := by
  let f := fun t => Real.exp (w t - t)
  have hf : Continuous f := (hw.sub continuous_id').rexp
  have hp : ∀ t, 0 < f t := fun _ => Real.exp_pos _
  let Z := ∫ t in (0:ℝ)..L, f t
  have hZ : 0 < Z := integral_pos hf hp hL
  let F := fun t => 1 - (∫ s in (0:ℝ)..t, f s) / Z
  have hF (t : ℝ) : HasDerivAt F (-(f t / Z)) t :=
    ((primitive_deriv hf t).div_const Z).const_sub 1
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt
  have hF0 : F 0 = 1 := by simp [F]
  have hFL : F L = 0 := sub_eq_zero.mpr (div_self hZ.ne').symm
  have hFi (t : ℝ) (ht : t ∈ Ioo 0 L) : 0 < F t ∧ F t < 1 := by
    have hlt : (∫ s in (0:ℝ)..t, f s) < Z := by
      have he := intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable (μ := volume) 0 t) (hf.intervalIntegrable t L)
      exact (lt_add_of_pos_right _ (integral_pos hf hp ht.2)).trans_eq he
    exact ⟨sub_pos.mpr ((div_lt_one hZ).mpr hlt),
      sub_lt_self _ (div_pos (integral_pos hf hp ht.1) hZ)⟩
  let g := fun t => (d t)^2
  let A := fun t => F t * (w t - t - Real.log Z) - entropyPrimitive (F t) -
    (∫ s in (0:ℝ)..t, g s)/4
  have hg : Continuous g := hd.pow 2
  have hAc : Continuous A := by
    have hG : Continuous (fun t => ∫ s in (0:ℝ)..t, g s) :=
      continuous_iff_continuousAt.mpr fun t => (primitive_deriv hg t).continuousAt
    exact ((hFc.mul ((hw.sub continuous_id').sub continuous_const)).sub
      (entropy_cont.comp hFc)).sub (hG.div_const _)
  have hA (t : ℝ) (ht : t ∈ Ioo 0 L) : ∃ a : ℝ, HasDerivAt A a t ∧ a ≤ 0 := by
    obtain ⟨h₁,h₂⟩ := hFi t ht
    have hq := ((hder t ht).sub (hasDerivAt_id' t)).sub_const (Real.log Z)
    have hE := (entropy_deriv h₁ h₂).comp t (hF t)
    refine ⟨_, (((hF t).mul hq).sub hE).sub ((primitive_deriv hg t).div_const 4), ?_⟩
    have hh := profile_deriv_bound (d t) h₁ h₂ (div_pos (hp t) hZ)
    rw [Real.log_div (hp t).ne' hZ.ne', show Real.log (f t) = w t - t from Real.log_exp _] at hh
    exact hh
  have ha : AntitoneOn A (Icc 0 L) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hAc.continuousOn
    · rw [interior_Icc]
      exact fun t ht => (hA t ht).choose_spec.1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨a,ha',hle⟩ := hA t ht
      rwa [ha'.deriv]
  have h := ha (left_mem_Icc.mpr hL.le) (right_mem_Icc.mpr hL.le) hL.le
  simp only [A,hF0,hFL,hw0,entropyPrimitive,intervalIntegral.integral_same,
    Real.log_one,Real.log_zero,sub_zero,sub_self,zero_mul,one_mul,zero_div] at h
  change Real.log Z ≤ 1 + (∫ s in (0:ℝ)..L, g s)/4
  linarith

/-- Half-line form, including integrability of the exponential.
No a priori bound on the profile or exponential integral is required. -/
theorem log_profile {w d : ℝ → ℝ}
    (hw : Continuous w) (hd : Continuous d) (hw0 : w 0 = 0)
    (hder : ∀ t ∈ Ioi (0:ℝ), HasDerivAt w (d t) t)
    (hE : IntegrableOn (fun t => (d t)^2) (Ioi (0:ℝ))) :
    IntegrableOn (fun t => Real.exp (w t - t)) (Ioi (0:ℝ)) ∧
    Real.log (∫ t in Ioi (0:ℝ), Real.exp (w t - t)) ≤
      1 + (∫ t in Ioi (0:ℝ), (d t)^2)/4 := by
  let f := fun t => Real.exp (w t - t)
  have hf : Continuous f := (hw.sub continuous_id').rexp
  have hp : ∀ t, 0 < f t := fun _ => Real.exp_pos _
  let C := 1 + (∫ t in Ioi (0:ℝ), (d t)^2)/4
  have hb (L : ℝ) (hL : 0 < L) : (∫ t in (0:ℝ)..L, f t) ≤ Real.exp C := by
    apply (Real.log_le_iff_le_exp (integral_pos hf hp hL)).mp
    refine (log_profile_interval hL hw hd hw0 (fun t ht => hder t ht.1)).trans ?_
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [intervalIntegral.integral_of_le hL.le]
    exact setIntegral_mono_set hE (Eventually.of_forall fun t => sq_nonneg (d t))
      (Eventually.of_forall fun _ ht => ht.1)
  have hi : IntegrableOn f (Ioi (0:ℝ)) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (Real.exp C) 0
      (fun L : ℝ => (hf.intervalIntegrable 0 L).1) tendsto_id ?_
    filter_upwards [Ioi_mem_atTop (0:ℝ)] with L hL
    simp_rw [Real.norm_eq_abs, abs_of_pos (hp _)]
    exact hb L hL
  have hpos : 0 < ∫ t in Ioi (0:ℝ), f t := by
    have h := integral_pos hf hp (zero_lt_one : (0:ℝ) < 1)
    rw [intervalIntegral.integral_of_le zero_le_one] at h
    exact h.trans_le (setIntegral_mono_set hi (Eventually.of_forall fun t => (hp t).le)
      (Eventually.of_forall fun _ ht => ht.1))
  refine ⟨hi,(Real.log_le_iff_le_exp hpos).mpr ?_⟩
  exact le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id)
    (eventually_atTop.2 ⟨1,fun L hL => hb L (zero_lt_one.trans_le hL)⟩)

end PaperAudit

#print axioms PaperAudit.log_profile
