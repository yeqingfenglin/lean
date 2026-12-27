import InteriorCMA.Profile
import InteriorCMA.Taylor
import InteriorCMA.DensityMean

/-!
# The integral bound for the radial test and the derivative of a weighted mean
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
open Metric Set MeasureTheory Filter Laplacian
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace InteriorCMA.Density

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {x o : E} {s L : ℝ} {g : E → ℝ} {f : ℝ → ℝ}

/-- Distributional lower bound Δg ≥ −L on the open ball. -/
def Lower (o : E) (g : E → ℝ) (L : ℝ) : Prop :=
  ∀ p : E → ℝ, ContDiff ℝ ∞ p → tsupport p ⊆ ball o 2 → (∀ z, 0 ≤ p z) →
    -L * (∫ z in ball o 2, p z) ≤ ∫ z in ball o 2, g z * (Δ p) z

def unitVol (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  volume.real (closedBall (0:E) 1)

theorem square_mass [Nontrivial E] :
    (∫ y in closedBall (0:E) 1, ‖y‖^2) = unitVol E * (Module.finrank ℝ E : ℝ) /
      ((Module.finrank ℝ E:ℝ)+2) := by
  let b := stdOrthonormalBasis ℝ E
  have h := ball_quadratic_average b (innerSL ℝ)
  have hp : 0 < unitVol E :=
    ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  change (⨍ y in closedBall (0:E) 1, ⟪y,y⟫) =
    (∑ i, ⟪b i,b i⟫)/((Module.finrank ℝ E:ℝ)+2) at h
  simp only [real_inner_self_eq_norm_sq,b.norm_eq_one,one_pow,Finset.sum_const,
    Finset.card_univ, Fintype.card_fin,nsmul_eq_mul,mul_one,setAverage_eq,smul_eq_mul] at h
  rw [mul_div_assoc, ← h]
  exact (mul_inv_cancel_left₀ hp.ne' _).symm

theorem Profile.test_mass [Nontrivial E] (hf : Profile f) :
    (∫ y : E, test f y) ≤ 2*unitVol E / ((Module.finrank ℝ E:ℝ)+2) := by
  let S := closedBall (0:E) 1
  have h := hf.test_smooth (E := E)
  have he : (∫ y in S, test f y) = ∫ y : E, test f y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hh : 1 < ‖y‖ := by simpa [S,mem_closedBall] using hy
    exact hf.outside (by nlinarith)
  have hi : IntegrableOn (fun y : E => ‖y‖^2) S volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
  have hj : IntegrableOn (fun _ : E => (1:ℝ)) S volume :=
    integrableOn_const measure_closedBall_lt_top.ne
  rw [← he]
  have hle : (∫ y in S, test f y) ≤ ∫ y in S, 1 - ‖y‖^2 := by
    apply setIntegral_mono_on (h.continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)) (hj.sub hi) measurableSet_closedBall
    intro y hy
    have hh : ‖y‖ ≤ 1 := by simpa [S,mem_closedBall] using hy
    exact (hf.inside (by nlinarith [norm_nonneg y] : ‖y‖^2 ≤ 1)).2
  apply hle.trans
  rw [integral_sub hj hi, setIntegral_const,smul_eq_mul,mul_one]
  unfold S
  rw [square_mass]
  change unitVol E - _ ≤ _
  exact le_of_eq (by field_simp; ring)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Profile.scaled_support (hf : Profile f) (x : E) (hs : 0 < s) :
    tsupport (scaled f x s) ⊆ closedBall x s := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  by_contra h
  have hd : s < ‖y-x‖ := by simpa [mem_closedBall,dist_eq_norm] using h
  have hq : 1 ≤ ‖y-x‖^2/s^2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  exact hy ((scaled_eq f x y s).trans (hf.outside hq))

theorem Profile.scaled_mass [Nontrivial E] (hf : Profile f) (hs : 0 < s)
    (hsub : closedBall x s ⊆ ball o 2) :
    (∫ y in ball o 2, scaled f x s y) ≤
      s ^ Module.finrank ℝ E * (2*unitVol E / ((Module.finrank ℝ E:ℝ)+2)) := by
  have he : (∫ y in ball o 2, scaled f x s y) = ∫ y, scaled f x s y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    by_contra h
    exact hy (hsub (hf.scaled_support x hs (subset_tsupport _ h)))
  rw [he]
  unfold scaled
  have eq := integral_sub_right_eq_self (μ := volume) (fun y : E => test f (s⁻¹ • y)) x
  rw [eq, Measure.integral_comp_inv_smul_of_nonneg volume (test f) hs.le,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hf.test_mass (E := E)) (by positivity)

def weighted (f : ℝ → ℝ) (g : E → ℝ) (o x : E) (s : ℝ) :=
  ∫ y in ball o 2, g y * weight f x s y

theorem Profile.weighted_deriv (hf : Profile f) (hi : IntegrableOn g (ball o 2) volume)
    (x : E) (hs : 0 < s) :
    HasDerivAt (weighted f g o x)
      (s/(2*s^Module.finrank ℝ E) * ∫ y in ball o 2, g y * (Δ (scaled f x s)) y) s := by
  let J := Icc (s/2) (2*s)
  let D (r : ℝ) (y : E) := r/(2*r^Module.finrank ℝ E) * (Δ (scaled f x r)) y
  have hp : ∀ r ∈ J, 0 < r := fun _ h => (half_pos hs).trans_le h.1
  have hd : ContinuousOn (fun z : ℝ × E => D z.1 z.2)
      (J ×ˢ closedBall o 2) := by
    have h1 := hf.smooth.continuous
    have h2 := (contDiff_infty_iff_deriv.mp hf.smooth).2.continuous
    intro z hz
    apply ContinuousAt.continuousWithinAt
    have h3 := hp _ hz.1
    simp only [D,hf.scaled_laplacian]
    fun_prop (disch := positivity)
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod (isCompact_closedBall o 2)).exists_bound_of_continuousOn hd
  have hw (r : ℝ) (hr : 0 < r) : Continuous (weight f x r) := by
    have hf' := hf.smooth.continuous
    unfold weight
    fun_prop (disch := positivity)
  have hJ : J ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have h0 : Continuous (D s) := by
    have h1 := hf.smooth.continuous
    have h2 := (contDiff_infty_iff_deriv.mp hf.smooth).2.continuous
    simp only [D,hf.scaled_laplacian]
    fun_prop (disch := positivity)
  have hmeas := hi.aestronglyMeasurable
  obtain ⟨B,hB⟩ := (isCompact_closedBall o 2).exists_bound_of_continuousOn
    (hw s hs).continuousOn
  have hInt : IntegrableOn (fun y => g y * weight f x s y) (ball o 2) volume :=
    hi.mul_bdd (hw s hs).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_ball (fun y hy => hB y (ball_subset_closedBall hy)))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r y => g y * weight f x r y) (F' := fun r y => g y * D r y)
    hJ ((eventually_mem_set.mpr hJ).mono fun r hr =>
      hmeas.mul (hw r (hp r hr)).aestronglyMeasurable)
    hInt (hmeas.mul h0.aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_ball (fun y hy r hr => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hK (r,y) ⟨hr,ball_subset_closedBall hy⟩) (norm_nonneg _)))
    (hi.norm.mul_const K) (Eventually.of_forall fun y r hr =>
      (hf.weight_deriv x y (hp r hr)).const_mul (g y))
  have he (y : E) : g y * D s y =
      s/(2*s^Module.finrank ℝ E) * (g y * (Δ (scaled f x s)) y) := by unfold D; ring
  simp only [he,integral_const_mul] at h
  exact h.2

end InteriorCMA.Density
