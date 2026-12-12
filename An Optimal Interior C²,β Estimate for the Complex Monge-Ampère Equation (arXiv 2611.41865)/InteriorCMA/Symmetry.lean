import InteriorCMA.Green
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Symmetry of Green averaging in Section 4.1

Only the test function has compact support. At each Fubini step the
translated supports stay in a fixed compact set as the averaging
parameter ranges over a compact domain. This gives the required
integrability without any growth condition on the other function.
-/

set_option autoImplicit false
noncomputable section
namespace InteriorCMA
open MeasureTheory Metric Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Fubini for a continuous integrand vanishing uniformly outside a compact
set in the first variable. -/
private theorem compact_swap
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : E → Y → ℝ} (hF : Continuous F.uncurry)
    {B : Set Y} (hB : IsCompact B)
    (hz : ∃ K : Set E, IsCompact K ∧ ∀ x ∉ K, ∀ y ∈ B, F x y = 0) :
    (∫ x, ∫ y in B, F x y) = ∫ y in B, ∫ x, F x y := by
  obtain ⟨K, hK, hzero⟩ := hz
  have hi : Integrable F.uncurry ((volume.restrict K).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict]
    exact hF.continuousOn.integrableOn_compact (hK.prod hB)
  have hx : ∀ x ∉ K, (∫ y in B, F x y) = 0 :=
    fun x h => setIntegral_eq_zero_of_forall_eq_zero (hzero x h)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hx, integral_integral_swap hi]
  exact setIntegral_congr_fun hB.measurableSet (fun y hy =>
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x h => hzero x h y hy))

variable {f u : E → ℝ} {t : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- A compact set valid simultaneously for all radii with |s| ≤ t. -/
private theorem shifted_support (hc : HasCompactSupport f) (t : ℝ) :
    ∃ K : Set E, IsCompact K ∧ ∀ x ∉ K, ∀ s : ℝ, |s| ≤ t →
      ∀ y ∈ closedBall (0 : E) 1, f (x + s • y) = 0 := by
  obtain ⟨L, hL, hzero⟩ := exists_compact_iff_hasCompactSupport.mpr hc
  obtain ⟨R, hR⟩ := hL.isBounded.exists_norm_le
  refine ⟨closedBall (0 : E) (R + t), isCompact_closedBall _ _, ?_⟩
  intro x hx s hs y hy
  apply hzero
  intro hp
  apply hx
  rw [mem_closedBall, dist_zero_right]
  calc
    ‖x‖ = ‖x + s • y - s • y‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖x + s • y‖ + ‖s • y‖ := norm_sub_le _ _
    _ ≤ R + t := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add (hR _ hp) ((mul_le_of_le_one_right (abs_nonneg _)
        (by simpa using hy : ‖y‖ ≤ 1)).trans hs)

private theorem mean_support (hc : HasCompactSupport f) (t : ℝ) :
    ∃ K : Set E, IsCompact K ∧ ∀ x ∉ K, ∀ s ∈ Icc (0 : ℝ) t, ballMean f s x = 0 := by
  obtain ⟨K, hK, h⟩ := shifted_support hc t
  refine ⟨K, hK, ?_⟩
  intro x hx s hs
  have hz : (∫ y in closedBall (0 : E) 1, f (x + s • y)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (h x hx s (by rw [abs_of_nonneg hs.1]; exact hs.2))
  rw [ballMean, setAverage_eq, hz, smul_zero]

theorem hasCompactSupport_green (hc : HasCompactSupport f) (ht : 0 ≤ t) :
    HasCompactSupport (green f t) := by
  obtain ⟨K, hK, h⟩ := mean_support hc t
  apply HasCompactSupport.intro hK
  intro x hx
  rw [green, intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_zero_of_forall_eq_zero (fun s hs => by rw [h x hx s hs, mul_zero]), mul_zero]

private theorem integral_ballMean_repr (hf : Continuous f) (hu : Continuous u)
    (s : ℝ) (hc : HasCompactSupport f ∨ HasCompactSupport u) :
    (∫ x, f x * ballMean u s x) =
      (volume.real (closedBall (0:E) 1))⁻¹ *
        ∫ y in closedBall (0:E) 1, ∫ x, f x * u (x + s • y) := by
  let F (x y : E) := f x * u (x + s • y)
  have hF : Continuous F.uncurry := by unfold F Function.uncurry; fun_prop
  have hz : ∃ K : Set E, IsCompact K ∧ ∀ x ∉ K, ∀ y ∈ closedBall (0:E) 1, F x y = 0 := by
    rcases hc with h | h
    · obtain ⟨K, hK, h0⟩ := exists_compact_iff_hasCompactSupport.mpr h
      exact ⟨K, hK, fun x hx _ _ => by simp [F, h0 x hx]⟩
    · obtain ⟨K, hK, h0⟩ := shifted_support h |s|
      exact ⟨K, hK, fun x hx y hy => by simp [F, h0 x hx s le_rfl y hy]⟩
  have hs := compact_swap hF (isCompact_closedBall (0:E) 1) hz
  unfold F at hs
  rw [← hs, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [ballMean, setAverage_eq, smul_eq_mul, integral_const_mul]
  ring

/-- Symmetry of the ball mean under Lebesgue integration. -/
theorem integral_ballMean_symm (hf : Continuous f) (hc : HasCompactSupport f)
    (hu : Continuous u) (s : ℝ) :
    (∫ x, f x * ballMean u s x) = ∫ x, u x * ballMean f s x := by
  rw [integral_ballMean_repr hf hu s (Or.inl hc), integral_ballMean_repr hu hf s (Or.inr hc)]
  congr 1
  have hneg : MeasurePreserving Neg.neg (volume : Measure E) volume :=
    (LinearIsometryEquiv.neg ℝ (E := E)).measurePreserving
  have he := hneg.setIntegral_preimage_emb (MeasurableEquiv.neg E).measurableEmbedding
    (fun y => ∫ x, u x * f (x + s • y)) (closedBall (0:E) 1)
  have hB : Neg.neg ⁻¹' closedBall (0:E) 1 = closedBall (0:E) 1 := by
    ext y
    simp [mem_closedBall, dist_zero_right]
  rw [hB] at he
  rw [← he]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro y _
  dsimp only
  rw [← integral_add_right_eq_self (μ := volume) (fun x => u x * f (x + s • -y)) (s • y)]
  simp only [smul_neg, add_neg_cancel_right, mul_comm]

private theorem integral_green_repr (hf : Continuous f) (hu : Continuous u)
    (hc : HasCompactSupport f ∨ HasCompactSupport u) (ht : 0 ≤ t) :
    (∫ x, f x * green u t x) =
      2 / t^2 * ∫ s in Icc (0:ℝ) t, s * ∫ x, f x * ballMean u s x := by
  let F (x : E) (s : ℝ) := s * (f x * ballMean u s x)
  have hF : Continuous F.uncurry := continuous_snd.mul
    ((hf.comp continuous_fst).mul ((continuous_ballMean hu).comp
      (continuous_snd.prodMk continuous_fst)))
  have hz : ∃ K : Set E, IsCompact K ∧ ∀ x ∉ K, ∀ s ∈ Icc (0:ℝ) t, F x s = 0 := by
    rcases hc with h | h
    · obtain ⟨K, hK, h0⟩ := exists_compact_iff_hasCompactSupport.mpr h
      exact ⟨K, hK, fun x hx _ _ => by simp [F, h0 x hx]⟩
    · obtain ⟨K, hK, h0⟩ := mean_support h t
      exact ⟨K, hK, fun x hx s hs => by simp [F, h0 x hx s hs]⟩
  have hs := compact_swap hF isCompact_Icc hz
  unfold F at hs
  simp_rw [integral_const_mul] at hs
  rw [← hs, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [green, intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
  simp_rw [mul_left_comm _ (f x), integral_const_mul]
  ring

/-- The symmetry of Green averaging used in Section 4.1. -/
theorem integral_green_symm (hf : Continuous f) (hc : HasCompactSupport f)
    (hu : Continuous u) (ht : 0 < t) :
    (∫ x, f x * green u t x) = ∫ x, u x * green f t x := by
  rw [integral_green_repr hf hu (Or.inl hc) ht.le,
    integral_green_repr hu hf (Or.inr hc) ht.le]
  simp_rw [integral_ballMean_symm hf hc hu]

theorem integral_green_error_symm (hf : Continuous f) (hc : HasCompactSupport f)
    (hu : Continuous u) (ht : 0 < t) :
    (∫ x, f x * (green u t x - u x)) = ∫ x, u x * (green f t x - f x) := by
  have h₁ : Integrable (fun x => f x * green u t x) :=
    (hf.mul (continuous_green hu ht.le)).integrable_of_hasCompactSupport hc.mul_right
  have h₂ : Integrable (fun x => f x * u x) :=
    (hf.mul hu).integrable_of_hasCompactSupport hc.mul_right
  have h₃ : Integrable (fun x => u x * green f t x) :=
    (hu.mul (continuous_green hf ht.le)).integrable_of_hasCompactSupport
      (hasCompactSupport_green hc ht.le).mul_left
  simp_rw [mul_sub, mul_comm (u _) (f _)]
  rw [integral_sub h₁ h₂, integral_sub h₃ h₂, integral_green_symm hf hc hu ht]

/-- The normalized difference has the same symmetry. -/
theorem integral_green_quotient_symm (hf : Continuous f) (hc : HasCompactSupport f)
    (hu : Continuous u) (ht : 0 < t) :
    (∫ x, f x * ((green u t x - u x) / t^2)) =
      ∫ x, u x * ((green f t x - f x) / t^2) := by
  simp_rw [← mul_div_assoc, integral_div, integral_green_error_symm hf hc hu ht]

end InteriorCMA

