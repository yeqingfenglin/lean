import KahlerRigidity.CheegerColding.MovingCenter
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Scale invariant mean value estimate for holomorphic functions

The interior gradient estimate and uniform noncollapse suffice for the
mean value inequality. We maximize the product of the norm of the function
and the nth power of the distance to the boundary. The gradient estimate
keeps the norm large on a ball whose radius is a fixed fraction of that
distance. All constants are independent of the center and the radius.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000
open Set Filter Metric MeasureTheory
open scoped Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

open KahlerRigidity.CheegerColding

variable {n : ℕ} {X : Type*} [MetricSpace X] [ProperSpace X]
  {A : Subalgebra ℂ (X → ℂ)}


/-- Interior estimate on all balls lying within a given ball. -/
def InteriorEstimate {X : Type*} [MetricSpace X] (C : ℝ) (f : X → ℂ)
    (x : X) (R : ℝ) : Prop :=
  ∀ p : X, ∀ r M : ℝ, 0 < r → 0 < M → dist x p + 2*r ≤ R →
    (∀ y, dist p y ≤ 2*r → ‖f y‖ ≤ M) →
    ∀ y z, dist p y ≤ r → dist p z ≤ r →
      dist (f y) (f z) ≤ C * M * (dist y z / r)

private theorem large_subball {C : ℝ} (hC : 0 < C) (hn : 0 < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : X → ℂ, Continuous f → ∀ (x : X) (R : ℝ), 0 < R →
      InteriorEstimate C f x R →
      f x ≠ 0 → ∃ (y : X) (t : ℝ), 0 < t ∧
        R^n * ‖f x‖ ≤ t^n * ‖f y‖ ∧ ball y (c*t) ⊆ ball x R ∧
        ∀ z ∈ ball y (c*t), ‖f y‖/2 ≤ ‖f z‖ := by
  let c : ℝ := min (1/4) (1/(8*C*2^n))
  have hc : 0 < c := by unfold c; positivity
  have hc₁ : c ≤ 1/4 := min_le_left _ _
  have hc₂ : c * (8*C*2^n) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨c,hc,fun f hcont x R hR hg hx => ?_⟩
  let T := fun y => (R-dist x y)^n * ‖f y‖
  have ht : Continuous T :=
    ((continuous_const.sub (continuous_const.dist continuous_id)).pow _).mul hcont.norm
  have hx' : x ∈ closedBall x R := mem_closedBall_self hR.le
  obtain ⟨y,hy,hmax⟩ := (isCompact_closedBall x R).exists_isMaxOn ⟨x,hx'⟩ ht.continuousOn
  let t := R - dist x y
  have he : R^n * ‖f x‖ ≤ t^n * ‖f y‖ := by
    simpa only [T,dist_self,sub_zero] using (show T x ≤ T y from hmax hx')
  have hh : 0 < t^n * ‖f y‖ := (mul_pos (pow_pos hR n) (norm_pos_iff.mpr hx)).trans_le he
  have ht₀ : 0 ≤ t := sub_nonneg.mpr (by rw [dist_comm]; exact mem_closedBall.mp hy)
  have ht' : 0 < t := ht₀.lt_of_ne (by
    intro h
    rw [← h,zero_pow hn.ne',zero_mul] at hh
    exact (lt_irrefl _ hh))
  have hy' := pos_of_mul_pos_right hh (pow_nonneg ht₀ _)
  have hb (z) (hz : dist y z ≤ 2*(t/4)) : ‖f z‖ ≤ 2^n * ‖f y‖ := by
    have hs : t/2 ≤ R-dist x z := by unfold t at *; linarith [dist_triangle x y z]
    have hz' : z ∈ closedBall x R := by rw [mem_closedBall,dist_comm]; linarith
    apply le_of_mul_le_mul_left _ (pow_pos (half_pos ht') n)
    refine ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (half_pos ht').le hs _)
      (norm_nonneg _)).trans (hmax hz')).trans_eq ?_
    change t^n * ‖f y‖ = _
    rw [← mul_assoc,← mul_pow,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hct : c*t ≤ t/4 := by linarith only [mul_le_mul_of_nonneg_right hc₁ ht₀]
  refine ⟨y,t,ht',he,fun z hz => ?_,fun z hz => ?_⟩
  · rw [mem_ball,dist_comm]
    rw [mem_ball,dist_comm] at hz
    unfold t at *
    linarith [dist_triangle x y z]
  · rw [mem_ball,dist_comm] at hz
    have h := hg y (t/4) (2^n * ‖f y‖) (by positivity) (by positivity)
      (by unfold t at *; linarith only [ht']) hb y z
      (by rw [dist_self]; positivity) (hz.le.trans hct)
    have hd : dist y z / (t/4) ≤ 4*c :=
      (div_le_iff₀ (by positivity)).mpr (hz.le.trans_eq (by ring))
    have hd' : dist (f y) (f z) ≤ ‖f y‖/2 := by
      refine (h.trans (mul_le_mul_of_nonneg_left hd (by positivity))).trans ?_
      linarith only [mul_le_mul_of_nonneg_right hc₂ (norm_nonneg (f y))]
    linarith [norm_sub_norm_le (f y) (f z),dist_eq_norm (f y) (f z)]

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ]

theorem integral_on_ball {f : X → ℝ} (hf : Continuous f) (x : X) (r : ℝ) :
    IntegrableOn f (ball x r) μ :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall

/-- Mean value bound expressed in unnormalized volume. -/
def MeanBound (A : Subalgebra ℂ (X → ℂ)) (μ : Measure X) (n : ℕ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ f ∈ A, ∀ (x : X) (R : ℝ), 0 < R →
    R^(2*n) * ‖f x‖^2 ≤ B * ∫ z in ball x R, ‖f z‖^2 ∂μ

theorem mean_bound_on {C : ℝ} (hC : 0 < C) (hn : 0 < n)
    {a : ℝ} (ha : 0 < a)
    (hvol : ∀ (x : X) (r : ℝ), 0 < r → a*r^(2*n) ≤ μ.real (ball x r)) :
    ∃ B : ℝ, 0 < B ∧ ∀ (f : X → ℂ), Continuous f → ∀ x R, 0 < R →
      InteriorEstimate C f x R →
      R^(2*n) * ‖f x‖^2 ≤ B * ∫ z in ball x R, ‖f z‖^2 ∂μ := by
  obtain ⟨c,hc',hl⟩ := large_subball (X := X) hC hn
  refine ⟨4/(a*c^(2*n)),by positivity,fun f hf x R hR hg => ?_⟩
  have hi := integral_on_ball (μ := μ) (hf.norm.pow 2) x R
  have hnn : 0 ≤ᵐ[μ.restrict (ball x R)] fun z => ‖f z‖^2 :=
    Eventually.of_forall fun _ => sq_nonneg _
  by_cases hx : f x = 0
  · rw [hx,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_nonneg (by positivity) (integral_nonneg_of_ae hnn)
  obtain ⟨y,t,ht,he,hsub,hb⟩ := hl f hf x R hR hg hx
  have hlow : a * (c*t)^(2*n) * (‖f y‖/2)^2 ≤ ∫ z in ball x R, ‖f z‖^2 ∂μ := by
    apply (mul_le_mul_of_nonneg_right (hvol y _ (mul_pos hc' ht)) (sq_nonneg _)).trans
    rw [← smul_eq_mul,← setIntegral_const]
    exact (setIntegral_mono_on (integral_on_ball continuous_const y (c*t)) (hi.mono_set hsub)
      measurableSet_ball (fun z hz => pow_le_pow_left₀ (by positivity) (hb z hz) 2)).trans
      (setIntegral_mono_set hi hnn (Eventually.of_forall fun z hz => hsub hz))
  apply le_trans _ (mul_le_mul_of_nonneg_left hlow (by positivity))
  rw [mul_comm 2 n,pow_mul,← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) he 2).trans_eq ?_
  rw [mul_pow c t,pow_mul t]
  field_simp
  ring

theorem mean_bound (hg : UniformGradient A) (hn : 0 < n)
    (hc : ∀ f ∈ A, Continuous f) {a : ℝ} (ha : 0 < a)
    (hvol : ∀ (x : X) (r : ℝ), 0 < r → a*r^(2*n) ≤ μ.real (ball x r)) :
    MeanBound A μ n := by
  obtain ⟨C,hC,hg⟩ := hg
  obtain ⟨B,hB,hb⟩ := mean_bound_on hC hn ha hvol
  exact ⟨B,hB,fun f hf x R hR => hb f (hc f hf) x R hR
    (fun p r M hr hM _ => hg p f hf r M hr hM)⟩

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
