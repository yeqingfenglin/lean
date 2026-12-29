import CheegerColding.BorelInverse
import CheegerColding.Excess
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Approximating linear functions by heights of distant poles

The approximation on the source ball is expressed using one fixed
return map, independent of the chosen vector. This gives pointwise
linear relations between different limiting height functions.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {v x : V} {t R ε : ℝ}

theorem euclidean_height_error (hv : ‖v‖ = 1) (hx : ‖x‖ ≤ R) (ht : R < t) (hε : 0 < ε)
    (h : R^2 ≤ ε * (t-R)) :
    |t - dist x (t • v) - inner ℝ x v| ≤ ε := by
  let d := dist x (t • v)
  let b := inner ℝ x v
  have hr := (norm_nonneg _).trans hx
  have ht' := hr.trans_lt ht
  have hb : |b| ≤ ‖x‖ := by simpa only [b,hv,mul_one] using abs_real_inner_le_norm x v
  have hb' := (le_abs_self b).trans (hb.trans hx)
  have hs : t-R ≤ t-b+d := by linarith only [hb',show 0 ≤ d from dist_nonneg]
  have hp : 0 < t-b+d := (sub_pos.mpr ht).trans_le hs
  have hd : d^2 = ‖x‖^2 - 2*t*b + t^2 := by
    unfold d b
    rw [dist_eq_norm,norm_sub_sq_real,real_inner_smul_right,norm_smul,hv,
      Real.norm_eq_abs,abs_of_pos ht']
    ring
  have he : (t-d-b)*(t-b+d) = b^2 - ‖x‖^2 := by linarith only [hd]
  have hle : b^2 ≤ ‖x‖^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  apply le_of_mul_le_mul_right _ hp
  change |t-d-b| *(t-b+d) ≤ _
  rw [← show |t-b+d| = t-b+d from abs_of_pos hp,← abs_mul,he,
    abs_of_nonpos (sub_nonpos.mpr hle),abs_of_pos hp]
  linarith only [sq_nonneg b,pow_le_pow_left₀ (norm_nonneg _) hx 2,h,
    mul_le_mul_of_nonneg_left hs hε.le]

variable [MeasurableSpace V]
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  {p : ∀ i, X i} {L : PointedLimit (0:V) X p}

theorem PointedLimit.BorelInverse.linear_poles (A : L.BorelInverse)
    (hv : ‖v‖ = 1) (hR : 0 < R) (hε : 0 < ε) {δ T : ℝ} (hδ : 0 < δ) (hT : 0 < T) :
    ∀ᶠ i in atTop, ∃ a b : X i, T ≤ dist a (p i) ∧ T ≤ dist b (p i) ∧
      excess a b (p i) < δ ∧ ∀ z ∈ closedBall (p i) R,
        |dist (p i) a - dist z a - inner ℝ (A.pull i z) v| < ε := by
  let η := min (ε/4) 1
  have hη := lt_min (by positivity : 0 < ε/4) zero_lt_one
  let t := T + 1 + (R+1) + (R+1)^2 / η
  have ht : (R+1)^2 ≤ η * (t - (R+1)) := by
    rw [mul_comm η,← div_le_iff₀ hη]
    unfold t
    linarith
  have ht₁ : R+1 < t := by
    unfold t
    have hp : 0 < (R+1)^2 / η := div_pos (by positivity) hη
    linarith
  have ht₂ : T+1 ≤ t := by
    unfold t
    have hp : 0 < (R+1)^2 / η := div_pos (by positivity) hη
    linarith
  have htp : 0 < t := by linarith
  let a := t • v
  let b := (-t) • v
  have ha : dist a 0 = t := by simp [a,norm_smul,hv,abs_of_pos htp]
  have hb : dist b 0 = t := by simp [b,norm_smul,hv,abs_of_pos htp]
  have hab : dist a b = 2*t := by
    unfold a b
    rw [dist_eq_norm,← sub_smul,norm_smul,hv,mul_one,Real.norm_eq_abs,abs_of_pos (by linarith)]
    ring
  have he := ((L.dist_tendsto a 0).add (L.dist_tendsto b 0)).sub (L.dist_tendsto a b)
  rw [ha,hb,hab,show t+t-2*t = 0 by ring] at he
  have hy : 0 < η := hη
  filter_upwards [he.eventually (gt_mem_nhds hδ),A.grows.eventually (eventually_ge_atTop R),
    A.tracks t htp η hy,L.distortion t htp η hy] with i hi hg hA hL
  have h₀ := mem_closedBall_self (x := (0:V)) htp.le
  have ha' : a ∈ closedBall (0:V) t := mem_closedBall.mpr ha.le
  have hb' : b ∈ closedBall (0:V) t := mem_closedBall.mpr hb.le
  have h₁ := hL a ha' 0 h₀
  have h₂ := hL b hb' 0 h₀
  rw [L.base,ha] at h₁
  rw [L.base,hb] at h₂
  have hu : η ≤ 1 := min_le_right _ _
  have hv' : η ≤ ε/4 := min_le_left _ _
  refine ⟨L.sample i a,L.sample i b,?_,?_,?_,?_⟩
  · linarith only [(abs_le.mp h₁).1,ht₂,hu]
  · linarith only [(abs_le.mp h₂).1,ht₂,hu]
  · simpa only [L.base,excess] using hi
  intro z hz
  have hz' := hA z (closedBall_subset_closedBall hg hz)
  have h₃ := hz' 0 h₀
  rw [L.base,dist_zero_right] at h₃
  have hx : ‖A.pull i z‖ ≤ R+1 := by
    linarith only [(abs_le.mp h₃).2,hu,mem_closedBall.mp hz]
  have h₄ := hz' a ha'
  have h₅ : |t - dist (A.pull i z) a - inner ℝ (A.pull i z) v| ≤ η :=
    euclidean_height_error hv hx ht₁ hy ht
  rw [dist_comm (p i)]
  rw [abs_lt]
  obtain ⟨h₆,h₇⟩ := abs_le.mp h₁
  obtain ⟨h₈,h₉⟩ := abs_le.mp h₄
  obtain ⟨h₁₀,h₁₁⟩ := abs_le.mp h₅
  constructor <;> linarith only [h₆,h₇,h₈,h₉,h₁₀,h₁₁,hv',hε]

end CheegerColding
