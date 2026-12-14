import KahlerRigidity.CheegerColding.BallMean
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Ball means from the radial weak equation

Testing the Euclidean equation against radial potentials suffices. We
differentiate the scaled kernel under the integral and use the equation
to prove constancy in the scale. Smooth cutoffs converging to the unit
ball indicator recover the ordinary mean-value identity.
-/

noncomputable section

namespace KahlerRigidity.CheegerColding

open MeasureTheory Metric Set Filter
open scoped ContDiff Topology

variable {k : ℕ} {F : EuclideanSpace ℝ (Fin k) → ℂ}
local notation "Y" => EuclideanSpace ℝ (Fin k)

/-- Divergence of the vector field `t ↦ φ (R² ‖t‖²) • t`. -/
def radialTest (φ : ℝ → ℝ) (R : ℝ) (t : Y) : ℝ :=
  (k : ℝ) * φ (R^2 * ‖t‖^2) + 2 * (R^2 * ‖t‖^2) * deriv φ (R^2 * ‖t‖^2)

/-- The distributional Laplace equation restricted to smooth radial tests.
The center and inverse radius vary, and no differentiability of F is required. -/
def RadialWeakHarmonic (F : Y → ℂ) : Prop :=
  Continuous F ∧ ∀ x, ∀ R : ℝ, 0 < R → ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
    (∀ u : ℝ, 1 ≤ u → φ u = 0) → (∫ t : Y, radialTest φ R t • F (x - t)) = 0

private theorem integral_deriv_local_support (A D : ℝ → Y → ℂ)
    (ha : ∀ u, Continuous (A u)) (hd : Continuous (Function.uncurry D))
    (hder : ∀ u t, HasDerivAt (fun s => A s t) (D u t) u)
    {R a b : ℝ} (hab : R ∈ Ioo a b) {K : Set Y} (hc : IsCompact K)
    (hs : ∀ u ∈ Ioo a b, ∀ t ∉ K, A u t = 0) :
    HasDerivAt (fun u => ∫ t, A u t) (∫ t, D R t) R := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hc :
    IsCompact (Icc a b ×ˢ K)).exists_bound_of_continuousOn hd.continuousOn
  have hi : Integrable (K.indicator fun _ => M) volume :=
    (continuousOn_const.integrableOn_compact hc).integrable_indicator hc.measurableSet
  have hbd : ∀ᵐ t : Y, ∀ u ∈ Ioo a b, ‖D u t‖ ≤ K.indicator (fun _ => M) t := by
    filter_upwards with t
    intro u hu
    by_cases ht : t ∈ K
    · rw [indicator_of_mem ht]
      exact hM (u,t) ⟨Ioo_subset_Icc_self hu,ht⟩
    · have he : (fun s => A s t) =ᶠ[𝓝 u] (fun _ => 0) := by
        filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv using hs v hv t ht
      have hz := (hder u t).unique ((hasDerivAt_const u (0 : ℂ)).congr_of_eventuallyEq he)
      rw [indicator_of_notMem ht, hz, norm_zero]
  have hr : Integrable (A R) volume :=
    (ha R).integrable_of_hasCompactSupport (HasCompactSupport.intro hc (hs R hab))
  have hdR : Continuous (D R) := hd.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioo.mem_nhds hab)
    (Eventually.of_forall fun u => (ha u).aestronglyMeasurable) hr hdR.aestronglyMeasurable
    hbd hi (Eventually.of_forall fun t u _ => hder u t)).2

variable {φ : ℝ → ℝ}

private theorem scaled_derivative_zero (h : RadialWeakHarmonic F) (x : Y)
    (hφ : ContDiff ℝ ∞ φ) (hφ₀ : ∀ u : ℝ, 1 ≤ u → φ u = 0) {R : ℝ} (hr : 0 < R) :
    HasDerivAt (fun u : ℝ => ∫ t : Y, (u^k * φ (u^2 * ‖t‖^2)) • F (x-t)) 0 R := by
  let A := fun (u : ℝ) (t : Y) => (u^k * φ (u^2 * ‖t‖^2)) • F (x-t)
  let D := fun (u : ℝ) (t : Y) =>
    ((k : ℝ) * u^(k-1) * φ (u^2 * ‖t‖^2) +
      u^k * (deriv φ (u^2 * ‖t‖^2) * (2*u*‖t‖^2))) • F (x-t)
  have hc := h.1
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hφ' := hφ₁.continuous_deriv le_rfl
  have hφc := hφ.continuous
  have ha (u : ℝ) : Continuous (A u) := by unfold A; fun_prop
  have hd : Continuous (Function.uncurry D) := by
    unfold Function.uncurry D
    fun_prop
  have hder (u : ℝ) (t : Y) : HasDerivAt (fun s => A s t) (D u t) u := by
    have hf := (hφ₁.differentiable one_ne_zero _).hasDerivAt.comp u
      ((hasDerivAt_pow 2 u).mul_const (‖t‖^2))
    simpa [A,D,Function.comp_def] using ((hasDerivAt_pow k u).mul hf).smul_const (F (x-t))
  have hs (u : ℝ) (hu : u ∈ Ioo (R/2) (2*R)) (t : Y) (ht : t ∉ closedBall (0 : Y) (2/R)) :
      A u t = 0 := by
    simp only [mem_closedBall,dist_zero_right,not_le] at ht
    have h₁ := (div_lt_iff₀ hr).mp ht
    have h₂ : 1 < u * ‖t‖ := by nlinarith [hu.1, norm_nonneg t]
    have h₃ : 1 ≤ u^2 * ‖t‖^2 := by rw [← mul_pow]; nlinarith
    simp [A,hφ₀ _ h₃]
  have h₀ := integral_deriv_local_support A D ha hd hder
    (show R ∈ Ioo (R/2) (2*R) from ⟨by linarith,by linarith⟩) (isCompact_closedBall _ _) hs
  have he (t : Y) : D R t = (R^k / R) • (radialTest φ R t • F (x - t)) := by
    rw [smul_smul]
    unfold D radialTest
    congr 1
    cases k with
    | zero => simp; field_simp
    | succ m => simp only [Nat.succ_sub_one,pow_succ]; field_simp
  simp_rw [he,integral_smul,h.2 x R hr φ hφ hφ₀,smul_zero] at h₀
  exact h₀

set_option maxHeartbeats 350000 in
/-- For the translated difference, every smooth radial average is zero. -/
theorem RadialWeakHarmonic.radial_mean (h : RadialWeakHarmonic F)
    (x : Y) {r : ℝ} (hr : 0 < r) (hφ : ContDiff ℝ ∞ φ)
    (hφ₀ : ∀ u : ℝ, 1 ≤ u → φ u = 0) :
    (∫ t : Y, φ (‖t‖^2) • (F (x - r • t) - F x)) = 0 := by
  let I := fun u : ℝ => ∫ t : Y, (u^k * φ (u^2 * ‖t‖^2)) • F (x - t)
  have hd (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) : HasDerivAt I 0 u :=
    scaled_derivative_zero h x hφ hφ₀ hu
  have hi : DifferentiableOn ℝ I (Ioi 0) :=
    fun u hu => (hd u hu).differentiableAt.differentiableWithinAt
  have hi' : (Ioi (0 : ℝ)).EqOn (deriv I) 0 := fun u hu => (hd u hu).deriv
  let A := fun (s : ℝ) (t : Y) => φ (‖t‖^2) • F (x - s • t)
  let J := fun s : ℝ => ∫ t, A s t
  have he (s : ℝ) (hs : 0 < s) : J s = I 1 := by
    have hs' := inv_pos.mpr hs
    have hi₁ : I s⁻¹ = I 1 :=
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hi hi' hs' (mem_Ioi.mpr (show (0 : ℝ) < 1 from zero_lt_one))
    rw [← hi₁]
    let g := fun t : Y => φ ((s⁻¹)^2 * ‖t‖^2) • F (x - t)
    have heq (t : Y) : g (s • t) = A s t := by
      unfold g A
      rw [norm_smul,Real.norm_of_nonneg hs.le,mul_pow,← mul_assoc,← mul_pow,
        inv_mul_cancel₀ hs.ne',one_pow,one_mul]
    have hsc := Measure.integral_comp_smul_of_nonneg volume g s (hR := hs.le)
    simp_rw [heq,finrank_euclideanSpace_fin] at hsc
    unfold J
    rw [hsc]
    unfold I g
    simp only [mul_smul,integral_smul,inv_pow]
  have hm (t : Y) (ht : t ∉ closedBall (0 : Y) 1) : φ (‖t‖^2) = 0 := by
    simp only [mem_closedBall,dist_zero_right,not_le] at ht
    exact hφ₀ _ (by nlinarith)
  have hF := h.1
  have hφc := hφ.continuous
  have hA : Continuous (Function.uncurry A) := by
    unfold Function.uncurry A
    fun_prop
  have hJ : Continuous J := by
    have heq (s : ℝ) : J s = ∫ t in closedBall (0 : Y) 1, A s t := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      simp [A, hm t ht]
    rw [funext heq]
    exact continuous_parametric_integral_of_continuous hA (isCompact_closedBall _ _)
  have h₀ : J 0 = I 1 := by
    have hs : Set.EqOn J (fun _ => I 1) (Ioi (0 : ℝ)) := he
    exact hs.closure hJ continuous_const (by simp)
  have hint (s : ℝ) : Integrable (A s) volume := by
    have hcont : Continuous (A s) := by unfold A; fun_prop
    apply hcont.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Y) 1)
    intro t ht
    simp [A,hm t ht]
  have heq (t : Y) : φ (‖t‖^2) • (F (x - r • t) - F x) = A r t - A 0 t := by
    simp [A,smul_sub]
  simp_rw [heq]
  rw [integral_sub (hint r) (hint 0),sub_eq_zero]
  exact (he r hr).trans h₀.symm

/-- Passage from smooth radial tests to the ordinary ball mean. The cutoffs
vanish on the boundary, so the proof needs no zero-sphere-measure assumption. -/
theorem RadialWeakHarmonic.ballMean (h : RadialWeakHarmonic F) : BallMeanValue F := by
  refine ⟨h.1, fun x r hr => ?_⟩
  let f := fun t : Y => F (x - r • t) - F x
  have hF := h.1
  have hf : Continuous f := by unfold f; fun_prop
  let φ := fun (j : ℕ) (u : ℝ) => Real.smoothTransition (j * (1 - u))
  have hφ (j : ℕ) : ContDiff ℝ ∞ (φ j) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  have hφ₀ (j : ℕ) (u : ℝ) (hu : 1 ≤ u) : φ j u = 0 :=
    Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg _) (sub_nonpos.mpr hu))
  let g := fun (j : ℕ) (t : Y) => φ j (‖t‖^2) • f t
  have he (j : ℕ) : (∫ t in ball (0 : Y) 1, g j t) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact h.radial_mean x hr (hφ j) (hφ₀ j)
    · intro t ht
      simp only [mem_ball,dist_zero_right,not_lt] at ht
      simp [g,hφ₀ j _ (show 1 ≤ ‖t‖^2 by nlinarith)]
  have hi : IntegrableOn f (ball (0 : Y) 1) volume :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hg (j : ℕ) : Continuous (g j) := by
    have hc := (hφ j).continuous
    unfold g
    fun_prop
  have hd (j : ℕ) : ∀ᵐ t ∂volume.restrict (ball (0 : Y) 1), ‖g j t‖ ≤ ‖f t‖ := by
    filter_upwards with t
    unfold g φ
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  have hl : ∀ᵐ t ∂volume.restrict (ball (0 : Y) 1),
      Tendsto (fun j => g j t) atTop (𝓝 (f t)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with t ht
    simp only [mem_ball, dist_zero_right] at ht
    have hp : 0 < 1 - ‖t‖^2 := by nlinarith [norm_nonneg t]
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
      (1 / (1 - ‖t‖^2)))] with j hj
    simp [g,φ,Real.smoothTransition.one_of_one_le ((div_le_iff₀ hp).mp hj)]
  have ht := tendsto_integral_of_dominated_convergence (fun t => ‖f t‖)
    (fun j => (hg j).aestronglyMeasurable) hi.norm hd hl
  have hz : (∫ t in ball (0 : Y) 1, f t) = 0 := by
    simp_rw [he] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hi' := Measure.setIntegral_comp_smul_of_pos volume (fun t => F (x-t) - F x)
    (ball (0 : Y) 1) hr
  rw [_root_.smul_ball hr.ne', smul_zero, Real.norm_of_nonneg hr.le, mul_one] at hi'
  exact (smul_eq_zero.mp (hi'.symm.trans hz)).resolve_left (by positivity)

end KahlerRigidity.CheegerColding
