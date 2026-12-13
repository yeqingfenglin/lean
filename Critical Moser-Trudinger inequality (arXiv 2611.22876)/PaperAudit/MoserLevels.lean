import CriticalMT.Layers
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Two levels of an absolutely continuous profile

Split the energy where the first level is reached. Use the single-interval
estimate with scale r on the right and with scale 2r on the left.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
open CriticalMT MeasureTheory Set

namespace PaperAudit

theorem moser_levels {n : ℕ} (hn : 0 < n) {w : ℝ → ℝ}
    (hc : ∀ a b : ℝ, a ≤ b → b ≤ 0 → AbsolutelyContinuousOnInterval w a b)
    (hm : MonotoneOn w (Iic 0)) (h0 : w 0 = 0)
    (hi : IntegrableOn (fun t => |deriv w t| ^ (n+1)) (Iic 0))
    (he : (∫ t in Iic (0:ℝ), |deriv w t| ^ (n+1)) ≤ 1)
    (step : ∀ a b r : ℝ, a ≤ b → b ≤ 0 → 0 < r →
      ((n:ℝ)+1)*r*((w b - w a) / levelRoot n n) ≤
      (b - a) + r^(n+1) * (∫ t in Ioc a b, |deriv w t| ^ (n+1)))
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ b : ℝ, (μ (Iic b)).toReal ≤ Real.exp b) :
    TwoLevelEstimates n 0 μ (fun k => {x | x ≤ 0 ∧ levelRoot n k ≤ -w x}) := by
  let f := fun t => |deriv w t| ^ (n+1)
  have hf (t : ℝ) : 0 ≤ f t := by unfold f; positivity
  have hsub {x a : ℝ} (ha : a ≤ 0) : Ioc x a ⊆ Iic (0:ℝ) := fun _ ht => ht.2.trans ha
  have hj (x : ℝ) : (∫ t in Ioc x 0, f t) ≤ 1 :=
    (setIntegral_mono_set hi (Filter.Eventually.of_forall hf)
      (Filter.Eventually.of_forall (hsub le_rfl))).trans he
  have bound {S : Set ℝ} {b : ℝ} (h : ∀ x ∈ S, x ≤ b) :
      (μ S).toReal ≤ Real.exp b :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (show S ⊆ Iic b from
      fun x hx => h x hx))).trans (hμ b)
  intro k hk
  have hn' : 0 < levelRoot n n := by unfold levelRoot; positivity
  by_cases hit : ∃ b : ℝ, b ≤ 0 ∧ levelRoot n k ≤ -w b
  · obtain ⟨b,hb,hbk⟩ := hit
    have cc : ContinuousOn w (Icc b 0) := by
      simpa only [uIcc_of_le hb] using (hc b 0 hb le_rfl).continuousOn
    obtain ⟨a,ha,heq⟩ := intermediate_value_Icc hb cc
      (show -levelRoot n k ∈ Icc (w b) (w 0) from
        ⟨by linarith, by rw [h0]; exact neg_nonpos.mpr (levelRoot_nonneg n k)⟩)
    let A := ∫ t in Ioc a 0, f t
    have h1 : A ≤ 1 := hj a
    have ha0 := ha.2
    have first (r : ℝ) (hr : 0 < r) :
        ((n:ℝ)+1)*r*height n k ≤ -a + r^(n+1)*A := by
      have h := step a 0 r ha0 le_rfl hr
      rw [h0, heq, zero_sub, neg_neg, zero_sub] at h
      exact h
    refine ⟨1-A,sub_nonneg.mpr h1,?_,?_⟩
    · intro r hr
      apply bound
      rintro x ⟨hx,hk'⟩
      rcases le_total x a with hxa|hax
      · linarith only [first r hr,hxa]
      have hle : (∫ t in Ioc x 0, f t) ≤ A :=
        setIntegral_mono_set (hi.mono_set (hsub le_rfl)) (Filter.Eventually.of_forall hf)
          (Filter.Eventually.of_forall (Ioc_subset_Ioc hax le_rfl))
      have h := step x 0 r hx le_rfl hr
      rw [h0,zero_sub,zero_sub] at h
      have hl : height n k ≤ -w x / levelRoot n n :=
        div_le_div_of_nonneg_right hk' hn'.le
      change ((n:ℝ)+1)*r*(-w x / levelRoot n n) ≤ -x + r^(n+1)*(∫ t in Ioc x 0, f t) at h
      linarith only [h,mul_le_mul_of_nonneg_left hle (show 0 ≤ r^(n+1) by positivity),
        mul_le_mul_of_nonneg_left hl (show 0 ≤ ((n:ℝ)+1)*r by positivity)]
    intro l hkl r hr
    apply bound
    rintro x ⟨hx,hl⟩
    have hxa : x ≤ a := by
      by_contra! h
      have hm' := hm (show a ∈ Iic (0:ℝ) from ha0) hx h.le
      linarith only [hm',heq,hl,levelRoot_strictMono hn hkl]
    let B := ∫ t in Ioc x a, f t
    have hBA : B + A ≤ 1 := by
      have hj' := hj x
      rw [← Ioc_union_Ioc_eq_Ioc hxa ha0, setIntegral_union
        (show Disjoint (Ioc x a) (Ioc a 0) from disjoint_left.mpr
          (fun _ ha' hb' => (not_lt.mpr ha'.2) hb'.1)) measurableSet_Ioc
          (hi.mono_set (hsub ha0)) (hi.mono_set (hsub le_rfl))] at hj'
      exact hj'
    have ht := step x a (2*r) hxa ha0 (by positivity)
    change ((n:ℝ)+1)*(2*r)*((w a - w x) / levelRoot n n) ≤ a-x + (2*r)^(n+1)*B at ht
    have hgap : height n l - height n k ≤ (w a - w x) / levelRoot n n := by
      rw [height,height,← sub_div]
      exact div_le_div_of_nonneg_right (by linarith only [heq,hl]) hn'.le
    have hleft := (mul_le_mul_of_nonneg_left hgap
      (show 0 ≤ ((n:ℝ)+1)*(2*r) by positivity)).trans ht
    rw [mul_pow,pow_succ (2:ℝ) n] at hleft
    have hn1 : (2:ℝ) ≤ n+1 := by exact_mod_cast (show 2 ≤ n+1 by omega)
    have hc' : 2 * B ≤ ((n:ℝ)+1)*(1-A) := by
      nlinarith only [hBA,mul_nonneg (sub_nonneg.mpr hn1) (sub_nonneg.mpr h1)]
    linarith only [hleft,first r hr,
      mul_le_mul_of_nonneg_left hc' (show 0 ≤ r^(n+1)*2^n by positivity),
      mul_le_mul_of_nonneg_left h1 (show 0 ≤ r^(n+1) by positivity)]
  refine ⟨0,le_rfl,?_,?_⟩
  · intro r hr
    exact bound (fun x hx => (hit ⟨x,hx⟩).elim)
  intro l hkl r hr
  exact bound (fun x hx => (hit ⟨x,hx.1,(levelRoot_strictMono hn hkl).le.trans hx.2⟩).elim)

end PaperAudit
