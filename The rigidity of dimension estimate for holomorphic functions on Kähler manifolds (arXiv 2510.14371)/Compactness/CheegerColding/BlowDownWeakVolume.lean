import CheegerColding.BlowDownVolume
import CheegerColding.BlowDownRenormalized
import CheegerColding.BlowDownReturn
import CheegerColding.PullBounds

/-!
# Weak convergence on moving Euclidean balls

One measurable family of coordinates works for all radii and compactly
supported tests. Normalization uses only the volume of the marked unit
ball. This is the convention of the Kähler weak-volume hypothesis.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding.BlowDown

open CompactlySupported CompactlySupportedContinuousMap
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {m j : ℕ} {r : ℕ → Ioi (0 : ℝ)} {f : ℕ → Flat j → X}

/-- Normalized weak convergence on the given sequence, in the original
source metric and with the original volume measure. -/
def WeakVolume (μ : Measure X) (r : ℕ → Ioi (0 : ℝ))
    (f : ℕ → Flat j → X) (a : ℕ → X → Flat j) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ G : Flat j → ℝ, Continuous G → tsupport G ⊆ ball 0 L →
    Tendsto (fun i => (μ.real (ball (f i 0) ((r i).val * 1)))⁻¹ *
      ∫ y in ball (f i 0) ((r i).val * L), G (a i y) ∂μ) atTop
      (𝓝 ((volume.real (ball (0 : Flat j) 1))⁻¹ * ∫ z, G z))

variable [BorelSpace X]

theorem Approximates.normalized_mass (h : Approximates (0 : Flat j) r f)
    (M : RicciModel m 0 X) (z : Flat j) {R : ℝ} (hR : 0 < R)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 R)) :
    Tendsto (fun i => M.volume.real (ball (f i z) ((r i).val * s i)) /
      M.volume.real (ball (f i 0) (r i).val)) atTop (𝓝 (R^j)) := by
  obtain ⟨W,d,b,hB,N,c,L,hv⟩ := h.measured_models M
  let _ : ∀ i, MetricSpace (W i) := d
  let _ : ∀ i, MeasurableSpace (W i) := b
  let _ : ∀ i, BorelSpace (W i) := hB
  have ht := renormalized_moving_mass L N tendsto_const_nhds z (fun i => L.sample i z)
    (by simp) hR hs
  refine ht.1.congr' (Eventually.of_forall fun i => ?_)
  simp only [← L.base i,hv,one_mul,mul_comm (s i),
    div_div_div_cancel_right₀ (pow_pos (show 0 < (r i).val from (r i).property) (m+1)).ne']

theorem Approximates.weakVolume (h : Approximates (0 : Flat j) r f)
    (M : RicciModel m 0 X) :
    ∃ a : ℕ → X → Flat j, (∀ i, Measurable (a i)) ∧
      (∀ R : ℝ, 0 < R → ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
        ∀ y : X, dist (f i 0) y ≤ (r i).val * R →
          ‖a i y‖ ≤ R + 1 ∧ dist y (f i (a i y)) < (r i).val * δ) ∧
      WeakVolume M.volume r f a := by
  choose W d b hB N e hm he hv using fun i => scaled_normalized M (r i)
  let _ : ∀ i, MetricSpace (W i) := d
  let _ : ∀ i, MeasurableSpace (W i) := b
  let _ : ∀ i, BorelSpace (W i) := hB
  let L := h.pointed e he
  obtain ⟨A⟩ := L.exists_borelInverse
  let a : ℕ → X → Flat j := fun i y => A.pull i (e i y)
  refine ⟨a,fun i => (A.measurable i).comp (hm i),?_,?_⟩
  · intro R hR δ hδ
    filter_upwards [A.pull_bounds 0 hR zero_lt_one,
      A.tracks (R+1) (by positivity) _ (half_pos hδ)] with i hb ht y hy
    have hx : e i y ∈ closedBall (L.sample i 0) R := by
      change e i y ∈ closedBall (e i (f i 0)) R
      rw [mem_closedBall,he,div_le_iff₀ (r i).property,dist_comm,mul_comm]
      exact hy
    obtain ⟨h₁,h₂,_⟩ := hb _ hx
    have h₃ := ht (e i y) h₁ (a i y) (mem_closedBall.mpr h₂)
    change |dist (a i y) (a i y) - dist (e i y) (e i (f i (a i y)))| ≤ _ at h₃
    rw [dist_self,he] at h₃
    refine ⟨by rw [dist_zero_right] at h₂; exact h₂,?_⟩
    rw [mul_comm,← div_lt_iff₀ (r i).property]
    linarith only [(abs_le.mp h₃).1,hδ]
  · intro R _ G hG hs
    let ν (i : ℕ) := (N i).normalizedVolume (e i (f i 0))
    have hc : HasCompactSupport G :=
      (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport _) (hs.trans ball_subset_closedBall)
    let g : C_c(Flat j,ℝ) := ⟨⟨G,hG⟩,hc⟩
    have ht := renormalized_convergence N tendsto_const_nhds A g
    change Tendsto (fun i => ∫ z, G z ∂A.push ν i) atTop (𝓝 (∫ z, G z ∂unitVolume j)) at ht
    rw [unitVolume,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv] at ht
    refine ht.congr' ?_
    filter_upwards [push_integral_eq A ν hG hs] with i hi
    have hmap : ν i = Measure.map (e i)
        ((M.volume (ball (f i 0) (r i).val))⁻¹ • M.volume) := hv i _
    rw [hi,hmap,setIntegral_map (f := fun y => G (A.pull i y)) measurableSet_ball
      (hG.measurable.comp (A.measurable i)).aestronglyMeasurable (hm i).aemeasurable,
      preimage_scaled_ball (r i).property (he i),Measure.restrict_smul,integral_smul_measure,
      smul_eq_mul,ENNReal.toReal_inv,mul_one,mul_comm R]
    rfl

end CheegerColding.BlowDown
