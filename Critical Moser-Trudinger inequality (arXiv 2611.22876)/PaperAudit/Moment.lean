import Compact
import PolarMirror
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
A reflection preserves the exponential integral. Among all functions with
that integral, moving a larger value towards the origin decreases the
first radial moment strictly whenever the pair was in the wrong order.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open KEBall MeasureTheory Set Filter Metric Topology
noncomputable section
namespace PaperAudit
open Disc

def gain (w : DiscMap) := ∫ x, Real.exp (w x) - 1
def moment (w : DiscMap) := ∫ x, ‖x‖ * w x

variable {L B : ℝ} {w v : DiscMap} {e : E 1} {t : ℝ}

private lemma support_disc {g : E 1 → ℝ} (h : ∀ x, 1 ≤ ‖x‖ → g x = 0) :
    HasCompactSupport g := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E 1) 1)
  intro x hx
  exact mem_closedBall_zero_iff.mpr (le_of_not_gt fun hr => hx (h x hr.le))

private lemma on_disc {g : E 1 → ℝ} (h : ∀ x, 1 ≤ ‖x‖ → g x = 0) :
    (∫ x in closedUnitBall 1, g x) = ∫ x, g x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  exact fun x hx => h x (le_of_not_gt fun hr => hx (mem_closedBall_zero_iff.mpr hr.le))

theorem gain_cont (L B : ℝ) : ContinuousOn gain (limits L B) := by
  let _ : CompactSpace (limits L B) := isCompact_iff_compactSpace.mp (limits_compact L B)
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hc : Continuous (fun p : limits L B × E 1 => Real.exp (p.1.val p.2) - 1) := by
    fun_prop
  refine (continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun w : limits L B => fun x => Real.exp (w.val x) - 1) hc
    (isCompact_closedBall (0:E 1) 1)).congr ?_
  intro w
  exact on_disc (g := fun x => Real.exp (w.val x) - 1)
    (fun x hx => by simp [limits_outside w.property x hx])

theorem moment_cont (L B : ℝ) : ContinuousOn moment (limits L B) := by
  let _ : CompactSpace (limits L B) := isCompact_iff_compactSpace.mp (limits_compact L B)
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hc : Continuous (fun p : limits L B × E 1 => ‖p.2‖ * p.1.val p.2) := by
    fun_prop
  refine (continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun w : limits L B => fun x => ‖x‖ * w.val x) hc
    (isCompact_closedBall (0:E 1) 1)).congr ?_
  intro w
  exact on_disc (g := fun x => ‖x‖ * w.val x)
    (fun x hx => by simp [limits_outside w.property x hx])

theorem normalized_gain (hw : w ∈ limits L B) :
    (∫ x in unitBall 1, Real.exp (w x) ∂volume0 1) = 1 + gain w / Real.pi := by
  have he : (∫ x in unitBall 1, Real.exp (w x) - 1) = gain w := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have h : 1 ≤ ‖x‖ := le_of_not_gt fun hr => hx (mem_ball_zero_iff.mpr hr)
    simp [limits_outside hw x h]
  have hi : IntegrableOn (fun x => Real.exp (w x)) (unitBall 1) :=
    (w.continuous.rexp.continuousOn.integrableOn_compact
      (isCompact_closedBall (0:E 1) 1)).mono_set ball_subset_closedBall
  rw [integral_sub hi (integrableOn_const measure_ball_lt_top.ne),setIntegral_const,
    Measure.real,volume_unitBall _ (by decide), ENNReal.toReal_ofReal (by positivity)] at he
  rw [setIntegral_volume0,← he]
  simp only [Nat.factorial_one,Nat.cast_one,pow_one,smul_eq_mul,mul_one,div_one]
  field_simp
  ring

private lemma pair_integral {g : E 1 → ℝ} (he : ‖e‖ = 1) (t : ℝ)
    (hg : Integrable g) :
    Integrable (fun x => g x + g (mirror e t x)) ∧
    (∫ x, g x + g (mirror e t x)) = 2 * ∫ x, g x := by
  have hp := mirror_measurePreserving he t
  have hi : Integrable (fun x => g (mirror e t x)) := hp.integrable_comp_of_integrable hg
  refine ⟨hg.add hi, ?_⟩
  rw [integral_add hg hi, hp.integral_comp (mirror_isometry he t).isClosedEmbedding.measurableEmbedding]
  exact (two_mul (∫ x, g x)).symm

private lemma pairs (he : ‖e‖ = 1) (ht : 0 < t) (hv : ∀ x, v x = pol e t w x) (x : E 1) :
    (v x = w x ∧ v (mirror e t x) = w (mirror e t x)) ∨
    (v x = w (mirror e t x) ∧ v (mirror e t x) = w x ∧
      ‖x‖ * v x + ‖mirror e t x‖ * v (mirror e t x) ≤
      ‖x‖ * w x + ‖mirror e t x‖ * w (mirror e t x)) := by
  rw [hv x, hv (mirror e t x)]
  unfold pol
  rw [mirror_involutive he t x]
  rcases lt_trichotomy ‖x‖ ‖mirror e t x‖ with h|h|h
  · rw [if_pos h.le,if_neg h.not_ge]
    rcases le_total (w x) (w (mirror e t x)) with hw|hw
    · rw [max_eq_right hw,min_eq_right hw]
      exact Or.inr ⟨rfl,rfl,by nlinarith only [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hw)]⟩
    · exact Or.inl ⟨max_eq_left hw,min_eq_left hw⟩
  · have hz : height e t x = 0 := by
      have hm := mirror_norm he t x
      rw [← h] at hm
      exact (mul_eq_zero.mp (show 4 * t * height e t x = 0 by linarith)).resolve_left
        (by positivity)
    left
    simp [mirror,hz]
  · rw [if_neg h.not_ge,if_pos h.le]
    rcases le_total (w x) (w (mirror e t x)) with hw|hw
    · exact Or.inl ⟨min_eq_left hw,max_eq_left hw⟩
    · rw [min_eq_right hw,max_eq_right hw]
      exact Or.inr ⟨rfl,rfl,by nlinarith only [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hw)]⟩

theorem pol_gain (hw : w ∈ limits L B) (hv : v ∈ limits L B)
    (he : ‖e‖ = 1) (ht : 0 < t) (hp : ∀ x, v x = pol e t w x) : gain w = gain v := by
  have hi (u : DiscMap) (hu : u ∈ limits L B) : Integrable (fun x => Real.exp (u x) - 1) :=
    (u.continuous.rexp.sub continuous_const).integrable_of_hasCompactSupport
      (support_disc fun x hx => by simp [limits_outside hu x hx])
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  unfold gain
  rw [← (pair_integral he t (hi w hw)).2,← (pair_integral he t (hi v hv)).2]
  apply integral_congr_ae
  filter_upwards with x
  rcases pairs he ht hp x with ⟨a,b⟩|⟨a,b,_⟩ <;> rw [a,b]
  ring

theorem ordered_of_moment (hw : w ∈ limits L B) (hv : v ∈ limits L B)
    (he : ‖e‖ = 1) (ht : 0 < t) (hp : ∀ x, v x = pol e t w x)
    (hm : moment w ≤ moment v) (x : E 1) (hx : ‖x‖ < ‖mirror e t x‖) :
    w (mirror e t x) ≤ w x := by
  let F := fun (u : DiscMap) (y : E 1) => ‖y‖ * u y + ‖mirror e t y‖ * u (mirror e t y)
  have hi (u : DiscMap) (hu : u ∈ limits L B) :
      Integrable (F u) ∧ (∫ y, F u y) = 2 * moment u :=
    pair_integral (g := fun y => ‖y‖ * u y) he t
      ((continuous_id'.norm.mul u.continuous).integrable_of_hasCompactSupport
        (support_disc fun y hy => by simp [limits_outside hu y hy]))
  have hc (u : DiscMap) : Continuous (F u) :=
    (continuous_id'.norm.mul u.continuous).add
      ((continuous_id'.norm.mul u.continuous).comp (mirror_smooth e t).continuous)
  have hnn : 0 ≤ (fun y => F w y - F v y) := by
    intro y
    apply sub_nonneg.mpr
    rcases pairs he ht hp y with ⟨a,b⟩|⟨_,_,h⟩
    · simp only [F,a,b,le_refl]
    · exact h
  by_contra! h
  have hlt : F w x - F v x ≠ 0 := by
    unfold F
    rw [hp x, hp (mirror e t x)]
    unfold pol
    rw [mirror_involutive he t x,if_pos hx.le,if_neg hx.not_ge,max_eq_right h.le,min_eq_right h.le]
    exact ne_of_gt (by nlinarith only [mul_pos (sub_pos.mpr hx) (sub_pos.mpr h)])
  have hpos := integral_pos_of_integrable_nonneg_nonzero ((hc w).sub (hc v))
    ((hi w hw).1.sub (hi v hv).1) hnn hlt
  change 0 < ∫ y, F w y - F v y at hpos
  rw [integral_sub (hi w hw).1 (hi v hv).1,(hi w hw).2,(hi v hv).2] at hpos
  linarith

end PaperAudit
