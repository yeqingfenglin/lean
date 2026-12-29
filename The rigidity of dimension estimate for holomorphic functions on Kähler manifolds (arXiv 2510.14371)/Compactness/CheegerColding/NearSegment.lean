import CheegerColding.PairStrip
import CheegerColding.TimeCost
import CheegerColding.BishopGromov

/-!
# The segment inequality for pairs near the diagonal

Both endpoints run over the same enlarged ball, with a symmetric
distance cutoff. After reversing the first half, the far-half bound
only uses the volume of balls on the scale of the cutoff.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {f : X → ℝ≥0∞} {s : ℝ}

section
variable [ProperSpace X] {μ : Measure X} [SFinite μ]

theorem integral_near_timeCost_le (hf : Continuous f) (B : Set X) (s : ℝ) :
    (∫⁻ x in B, ∫⁻ y in B, nearPair s (timeCost f) x y ∂μ ∂μ) ≤
      2 * ∫⁻ x in B, ∫⁻ y in B, nearPair s (segmentSecondHalf f) x y ∂μ ∂μ := by
  let H := nearPair s (segmentSecondHalf f)
  have hm : Measurable (Function.uncurry H) := measurable_nearPair s
    (measurable_segmentMinimum hf).lintegral_prod_right'
  have hs : Measurable (Function.uncurry (fun x y => H y x)) := hm.comp measurable_swap
  have hmx (x : X) : Measurable (H x) := hm.comp (measurable_prodMk_left (x := x))
  calc
    _ ≤ ∫⁻ x in B, ∫⁻ y in B, H x y + H y x ∂μ ∂μ := by
      apply lintegral_mono
      intro x
      apply lintegral_mono
      intro y
      by_cases h : y ∈ ball x s
      · have h' : x ∈ ball y s := mem_ball_comm.mp h
        simp only [H,nearPair,indicator_of_mem h,indicator_of_mem h']
        exact segment_split_integral hf.lowerSemicontinuous x y
      · rw [nearPair,indicator_of_notMem h]
        exact bot_le
    _ = _ := by
      simp_rw [lintegral_add_left (hmx _)]
      rw [lintegral_add_left hm.lintegral_prod_right,lintegral_lintegral_swap hs.aemeasurable,two_mul]

theorem integral_near_segment (hf : Continuous f) {A B U : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hU : MeasurableSet U)
    (hAB : A ⊆ B) (h₁ : ∀ x ∈ A, ball x s ⊆ B) (h₂ : ∀ x ∈ B, ball x (3*s) ⊆ U)
    {V C : ℝ≥0∞} (hV : ∀ x, μ (ball x (3*s)) ≤ V)
    (h : ∀ x ∈ B, ∀ t ∈ Icc (1/2 : ℝ) 1,
      (∫⁻ y in ball x s, segmentMinimum f x y t ∂μ) ≤
        C * ∫⁻ z in ball x (3*s), f z ∂μ) :
    (∫⁻ x in A, ∫⁻ y in ball x s, timeCost f x y ∂μ ∂μ) ≤
      2 * (C * (V * ∫⁻ z in U, f z ∂μ)) := by
  refine (lintegral_nearPair_mono μ _ hA hAB h₁).trans ((integral_near_timeCost_le hf B s).trans ?_)
  apply mul_le_mul_right
  refine le_trans ?_ (mul_le_mul_right (integral_moving_ball_le hf.measurable hB hU h₂ hV) C)
  rw [← lintegral_const_mul C (measurable_lintegral_ball μ (3*s) (f := fun _ => f)
    (hf.measurable.comp measurable_snd))]
  apply setLIntegral_mono' hB
  intro x hx
  rw [setLIntegral_nearPair]
  apply le_trans (lintegral_mono_set inter_subset_left)
  have hm : Measurable (Function.uncurry (segmentMinimum f x)) :=
    (measurable_segmentMinimum hf).comp
      ((measurable_const (a := x) |>.prodMk measurable_fst).prodMk measurable_snd)
  unfold segmentSecondHalf
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc
    _ ≤ ∫⁻ _ in Icc (1/2 : ℝ) 1, (C * ∫⁻ z in ball x (3*s), f z ∂μ) ∂volume :=
      setLIntegral_mono' measurableSet_Icc (h x hx)
    _ ≤ _ := by
      rw [setLIntegral_const,Real.volume_Icc]
      exact mul_le_of_le_one_right' (by norm_num)

end

variable {m : ℕ} {k : ℝ}

theorem RicciModel.near_segments (M : RicciModel m k X) (hk : k ≤ 1)
    (o : X) (hs : 0 < s) (hs₁ : s ≤ 1) (hf : Continuous f)
    {V : ℝ≥0∞} (hV : ∀ x, M.volume (ball x (3*s)) ≤ V) :
    (∫⁻ x in ball o 1, ∫⁻ y in ball x s, timeCost f x y ∂M.volume ∂M.volume) ≤
      2 * (segmentConstant (m+1) 1 1 * (V * ∫⁻ z in ball o 5, f z ∂M.volume)) := by
  let _ := M.connected
  let _ := M.charts
  let _ := M.smooth
  let _ := M.proper
  apply integral_near_segment hf measurableSet_ball (show MeasurableSet (ball o 2) from measurableSet_ball)
    measurableSet_ball (ball_subset_ball (by norm_num)) _ _ hV
  · intro x _ t ht
    have hh := segment_half M.D (by omega) M.complete M.intrinsic M.nonneg
      (o := x) hs (by
        intro y _
        simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,neg_mul] using M.ricci y)
      measurableSet_ball (Subset.refl _) hf (mem_ball_self hs) ht
    apply hh.trans
    apply mul_le_mul_left
    unfold segmentConstant
    have := M.nonneg
    gcongr
  · intro x hx
    exact ball_subset_ball' (by linarith only [hs₁,mem_ball.mp hx])
  · intro x hx
    exact ball_subset_ball' (by linarith only [hs₁,mem_ball.mp hx])

end CheegerColding
