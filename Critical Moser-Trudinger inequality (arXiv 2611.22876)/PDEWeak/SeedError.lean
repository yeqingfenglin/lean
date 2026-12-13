import PDEWeak.MeanField
import KEBall.CegrellMollifier
import KEBall.BedfordTaylorFiberChangeVariables

/-!
# A squared error estimate for mollifying continuous PSH data

We adapt the cutoff argument of `KEBall.CegrellMollifier` to a bounded
signed function with compact support. The sign is needed only for the
difference between its mollification and the potential on a larger ball.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff Topology NNReal Convolution
open KEBall KEBall.BedfordTaylor PshLines
open PshLines.FirstPass (ComplexModel)
open PshLines.Regularization.HolomorphicPullback

noncomputable section

namespace PDEWeak.Seed

variable {n : ℕ}

private theorem integrable_translationPairing_of_integrable
    {f k : ComplexModel n → ℝ} (hf : Integrable f volume) (hk : Integrable k volume)
    (heven : ∀ x, k (-x) = k x) :
    Integrable (translationPairing volume f k) volume := by
  rw [translationPairing_eq_convolution, show (fun x => k (-x)) = k from funext heven]
  exact hf.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hk

private theorem integral_mul_translationPairing_swap
    {f g k : ComplexModel n → ℝ}
    (hf : Integrable f volume) (hg : Continuous g) (hgs : HasCompactSupport g)
    (hk : Integrable k volume) (heven : ∀ x, k (-x) = k x) :
    (∫ x, g x * translationPairing volume f k x) =
      ∫ x, f x * translationPairing volume g k x := by
  obtain ⟨C, hC⟩ := hgs.exists_bound_of_continuous hg
  have hF : Integrable (fun z : ComplexModel n × ComplexModel n =>
      (f z.2 * k (z.1 - z.2)) * g z.1) (volume.prod volume) :=
    (hf.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hk).mul_bdd
      (hg.comp continuous_fst).aestronglyMeasurable (Eventually.of_forall fun z => hC z.1)
  calc
    _ = ∫ x, ∫ y, (f y * k (x - y)) * g x := by
      apply integral_congr_ae
      filter_upwards with x
      rw [translationPairing, mul_comm (g x), ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with y
      rw [show x - y = -(y - x) by abel, heven]
    _ = ∫ y, ∫ x, (f y * k (x - y)) * g x := integral_integral_swap hF
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [translationPairing, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      ring

private theorem dist_translationPairing_cutoff_le
    (χ : ComplexModel n → ℝ) {L : ℝ≥0} (hL : LipschitzWith L χ)
    {R : ℝ} (hR : 0 < R) (j : ℕ) (z : ComplexModel n) :
    dist (translationPairing volume χ (explicitRadialKernel R hR j) z) (χ z) ≤
      (L : ℝ) * (2 * (shrinkingBump (E := ComplexModel n) R hR j).rOut) := by
  let k := explicitRadialKernel (n := n) R hR j
  let r := (shrinkingBump (E := ComplexModel n) R hR j).rOut
  have hr : 0 < r := (shrinkingBump (E := ComplexModel n) R hR j).rOut_pos
  have hSupp : Function.support k ⊆ ball 0 (2 * r) := by
    apply subset_tsupport k |>.trans
    rw [explicitRadialKernel_tsupport R hR j]
    apply closedBall_subset_ball
    change r < 2 * r
    linarith
  have hMul : ContinuousLinearMap.mul ℝ ℝ = (ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] ℝ →L[ℝ] ℝ) := rfl
  rw [translationPairing_eq_convolution, show (fun x => k (-x)) = k from
    funext (explicitRadialKernel_neg R hR j), ← convolution_flip, hMul]
  have hFlip : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip =
      ContinuousLinearMap.lsmul ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    exact mul_comm y x
  rw [hFlip]
  apply dist_convolution_le (μ := volume) (mul_nonneg L.coe_nonneg (by linarith : 0 ≤ 2 * r)) hSupp
    (explicitRadialKernel_nonneg R hR j) (explicitRadialKernel_integral_one R hR j)
    hL.continuous.aestronglyMeasurable
  intro x hx
  exact (hL.dist_le_mul x z).trans (mul_le_mul_of_nonneg_left (mem_ball.mp hx).le L.coe_nonneg)


theorem pairing_bound {f : ComplexModel n → ℝ} {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M)
    (j : ℕ) (x : ComplexModel n) :
    ‖translationPairing volume f (explicitRadialKernel 1 one_pos j) x‖ ≤ M := by
  have hi : Integrable (explicitRadialKernel (n := n) 1 one_pos j) volume :=
    integrable_of_integral_eq_one (explicitRadialKernel_integral_one 1 one_pos j)
  rw [translationPairing]
  refine (norm_integral_le_of_norm_le ((hi.comp_sub_right x).const_mul M)
    (Eventually.of_forall fun y => ?_)).trans_eq ?_
  · rw [norm_mul, Real.norm_of_nonneg (explicitRadialKernel_nonneg 1 one_pos j _)]
    exact mul_le_mul_of_nonneg_right (hM y) (explicitRadialKernel_nonneg 1 one_pos j _)
  · rw [integral_const_mul, integral_sub_right_eq_self, explicitRadialKernel_integral_one, mul_one]

private theorem signed_error {f : ComplexModel n → ℝ} (hf : Integrable f volume)
    (χ : ContDiffBump (0 : ComplexModel n)) {L : ℝ≥0} (hL : LipschitzWith L χ)
    (j : ℕ) :
    (∫ x, χ x * translationPairing volume f (explicitRadialKernel 1 one_pos j) x -
      f x * χ x) ≤
      (∫ x, ‖f x‖) * ((L : ℝ) * (2 * (1 / ((j : ℝ) + 1)))) := by
  let k := explicitRadialKernel (n := n) 1 one_pos j
  let d := (L : ℝ) * (2 * (1 / ((j : ℝ) + 1)))
  have hk : Integrable k volume :=
    integrable_of_integral_eq_one (explicitRadialKernel_integral_one 1 one_pos j)
  have heven : ∀ x, k (-x) = k x := explicitRadialKernel_neg 1 one_pos j
  have hg := integrable_translationPairing_of_integrable hf hk heven
  have hχ : ∀ x, ‖χ x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg χ.nonneg]
    exact χ.le_one
  have hi : Integrable (fun x => f x * χ x) volume :=
    hf.mul_bdd χ.continuous.aestronglyMeasurable (Eventually.of_forall hχ)
  have hi' : Integrable (fun x => χ x * translationPairing volume f k x) volume :=
    hg.bdd_mul χ.continuous.aestronglyMeasurable (Eventually.of_forall hχ)
  have hc : Continuous (translationPairing volume χ k) :=
    (contDiff_translationPairing χ.continuous.locallyIntegrable
      (explicitRadialKernel_hasCompactSupport 1 one_pos j)
      (explicitRadialKernel_contDiff 1 one_pos j)).continuous
  have hi'' : Integrable (fun x => f x * translationPairing volume χ k x) volume :=
    hf.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall (pairing_bound hχ j))
  rw [integral_sub hi' hi, integral_mul_translationPairing_swap hf χ.continuous
    χ.hasCompactSupport hk heven, ← integral_sub hi'' hi]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hf.norm.mul_const d)
    (Eventually.of_forall fun x => ?_)).trans_eq ?_
  · rw [← mul_sub, norm_mul, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (dist_translationPairing_cutoff_le χ hL one_pos j x)
      (norm_nonneg _)
  · rw [integral_mul_const]

/-- The cutoff is one on the unit ball. The difference has a sign where
the cutoff is positive, and is bounded by twice the amplitude. -/
theorem squared_error {V : ComplexModel n → ℝ} (hv : Continuous V)
    {f : ComplexModel n → ℝ} (hf : Integrable f volume)
    {M : ℝ} (hM : 0 < M) (hfm : ∀ x, ‖f x‖ ≤ M)
    (he : EqOn f V (ball 0 2))
    (ho : ∀ j : ℕ, ∀ x ∈ ball 0 2,
      V x ≤ translationPairing volume f (explicitRadialKernel 1 one_pos j) x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
      (∫ x in unitBall n, (translationPairing volume f (explicitRadialKernel 1 one_pos j)
        (complexCoordinates n x) - V (complexCoordinates n x))^2 ∂volume0 n) ≤
        C * (1 / ((j : ℝ) + 1)) := by
  let χ : ContDiffBump (0 : ComplexModel n) := ⟨1, 2, one_pos, by norm_num⟩
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport χ.hasCompactSupport
    (show ContDiff ℝ ∞ χ from χ.contDiff) (by simp)
  let A := (n.factorial : ℝ) / Real.pi ^ n
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A * (2 * M) * (∫ x, ‖f x‖) * (L : ℝ) * 2, by positivity, fun j => ?_⟩
  let k := explicitRadialKernel (n := n) 1 one_pos j
  let p := translationPairing volume f k
  have hp : Continuous p := (contDiff_translationPairing hf.locallyIntegrable
    (explicitRadialKernel_hasCompactSupport 1 one_pos j)
    (explicitRadialKernel_contDiff 1 one_pos j)).continuous
  have hχ : ∀ x, ‖χ x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg χ.nonneg]
    exact χ.le_one
  have hi : Integrable (fun x => f x * χ x) volume :=
    hf.mul_bdd χ.continuous.aestronglyMeasurable (Eventually.of_forall hχ)
  have hi' : Integrable (fun x => χ x * p x) volume :=
    (χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport).mul_bdd
      hp.aestronglyMeasurable (Eventually.of_forall (pairing_bound hfm j))
  let B := ball (0 : ComplexModel n) 1
  let e := fun x => (p x - V x)^2
  have hei : Integrable (B.indicator e) volume := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact (((hp.sub hv).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hpw (x : ComplexModel n) :
      B.indicator e x ≤ 2 * M * (χ x * p x - f x * χ x) := by
    by_cases hx : x ∈ ball (0 : ComplexModel n) 2
    · have hpx : V x ≤ p x := ho j x hx
      rw [he hx]
      by_cases hx' : x ∈ B
      · rw [indicator_of_mem hx', χ.one_of_mem_closedBall (ball_subset_closedBall hx'),
          one_mul, mul_one]
        have hm : |V x| ≤ M := by rw [← he hx, ← Real.norm_eq_abs]; exact hfm x
        have hm' : |p x| ≤ M := by rw [← Real.norm_eq_abs]; exact pairing_bound hfm j x
        change (p x - V x)^2 ≤ _
        rw [sq]
        exact mul_le_mul_of_nonneg_right
          (by linarith [(abs_le.mp hm).1, (abs_le.mp hm').2]) (sub_nonneg.mpr hpx)
      · rw [indicator_of_notMem hx', mul_comm (V x), ← mul_sub]
        exact mul_nonneg (by positivity) (mul_nonneg χ.nonneg (sub_nonneg.mpr hpx))
    · have hx' : x ∉ B := fun h => hx (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) h)
      rw [indicator_of_notMem hx', χ.zero_of_le_dist (le_of_not_gt (mt mem_ball.mpr hx))]
      simp
  have heq := setIntegral_volume0_dilation_coordinates e one_pos
  simp only [one_pow, one_smul, one_mul] at heq
  calc
    _ = A * ∫ x in B, e x := heq
    _ = A * ∫ x, B.indicator e x := by rw [integral_indicator measurableSet_ball]
    _ ≤ A * ∫ x, 2 * M * (χ x * p x - f x * χ x) :=
      mul_le_mul_of_nonneg_left (integral_mono hei ((hi'.sub hi).const_mul _) hpw) hA
    _ = A * (2 * M) * ∫ x, χ x * p x - f x * χ x := by
      rw [integral_const_mul, ← mul_assoc A]
    _ ≤ A * (2 * M) * ((∫ x, ‖f x‖) * ((L : ℝ) * (2 * (1 / ((j : ℝ) + 1))))) :=
      mul_le_mul_of_nonneg_left (signed_error hf χ hL j) (by positivity)
    _ = _ := by ring

end PDEWeak.Seed

