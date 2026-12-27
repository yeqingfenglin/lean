import InteriorCMA.Smooth
import InteriorCMA.Radial
import InteriorCMA.Rect

/-!
# Rescaled convolution estimates independent of the small radius
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
open Metric Set MeasureTheory Filter Laplacian
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace InteriorCMA.Poisson
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A smooth test kernel that vanishes in a neighborhood of the
complement of the unit ball. -/
structure Bump (p : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ p
  vanishes : ∀ y : E, 1/2 < ‖y‖^2 → p y = 0

variable {p u : E → ℝ} {s A : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem kernel_bump (n : ℕ) : Bump (kernel (E := E) n) :=
  ⟨kernel_smooth n, fun _ h => kernel_zero n h.le⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rho_bump (n : ℕ) : Bump (rho (E := E) n) :=
  ⟨rho_smooth n, fun _ h => rho_zero n h⟩

def shrink (p : E → ℝ) (s : ℝ) (y : E) := p (s⁻¹ • y)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Bump.shrink_smooth (hp : Bump p) (s : ℝ) : ContDiff ℝ ∞ (shrink p s) :=
  hp.smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun y : E => s⁻¹ • y))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Bump.shrink_support (hp : Bump p) (hs : 0 < s) :
    tsupport (shrink p s) ⊆ ball (0:E) s := by
  intro y hy
  by_contra hout
  have hout' : s ≤ ‖y‖ := by simpa [mem_ball] using hout
  have h : 1 ≤ ‖s⁻¹ • y‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),le_inv_mul_iff₀ hs,mul_one]
    exact hout'
  apply absurd hy
  rw [notMem_tsupport_iff_eventuallyEq]
  have he : Continuous (fun z : E => ‖s⁻¹ • z‖^2) := by fun_prop
  filter_upwards [he.continuousAt.eventually (lt_mem_nhds
    (show 1/2 < ‖s⁻¹ • y‖^2 by nlinarith))] with z hz
  exact hp.vanishes _ hz

omit [MeasurableSpace E] [BorelSpace E] in
theorem Bump.shrink_compact (hp : Bump p) (hs : 0 < s) :
    HasCompactSupport (shrink p s) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) s)
    ((subset_tsupport _).trans ((hp.shrink_support hs).trans ball_subset_closedBall))

theorem derivative_bound {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y, ‖fderiv ℝ f y‖ ≤ K := by
  obtain ⟨C,hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (contDiff_infty_iff_fderiv.mp hf).2.continuous
  exact ⟨C,(norm_nonneg _).trans (hC 0),hC⟩

theorem scalar_norm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a : ℝ) (y : Y) : ‖a • y‖ = ‖a‖*‖y‖ := norm_smul a y

omit [MeasurableSpace E] [BorelSpace E] in
theorem Bump.exists_bound (hp : Bump p) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ y, ‖fderiv ℝ (fderiv ℝ p) y‖ ≤ A := by
  have hc : HasCompactSupport p := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) 1)
    intro y hy
    by_contra h
    have hz : 1 < ‖y‖ := by simpa [mem_closedBall] using h
    exact hy (hp.vanishes y (by nlinarith))
  exact derivative_bound (hc.fderiv ℝ) (contDiff_infty_iff_fderiv.mp hp.smooth).2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Bump.shrink_bound (hp : Bump p) (hA : 0 ≤ A)
    (hb : ∀ y, ‖fderiv ℝ (fderiv ℝ p) y‖ ≤ A) (s : ℝ) (y : E) :
    ‖fderiv ℝ (fderiv ℝ (shrink p s)) y‖ ≤ (s⁻¹)^2 * A := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro a ha
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro b hb'
  have h := affine_hessian hp.smooth s⁻¹ 0 y a b
  simp only [add_zero] at h
  unfold shrink
  rw [h,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h1 := (fderiv ℝ (fderiv ℝ p) (s⁻¹ • y)).le_of_opNorm_le (hb _) a
  rw [ha,mul_one] at h1
  simpa [hb'] using (fderiv ℝ (fderiv ℝ p) (s⁻¹ • y) a).le_of_opNorm_le h1 b

/-- A single rescaled potential at radius s. -/
def piece (p : E → ℝ) (s : ℝ) (u : E → ℝ) (x : E) :=
  (s^2/s^Module.finrank ℝ E) * conv (shrink p s) u x

theorem Bump.piece_diff (hp : Bump p) (hs : 0 < s) (hu : Continuous u) :
    Differentiable ℝ (piece p s u) ∧ Differentiable ℝ (fderiv ℝ (piece p s u)) ∧
    ∀ x, fderiv ℝ (fderiv ℝ (piece p s u)) x =
      (s^2/s^Module.finrank ℝ E) • fderiv ℝ (fderiv ℝ (conv (shrink p s) u)) x := by
  let c := s^2/s^Module.finrank ℝ E
  have hd (x : E) := conv_deriv (hp.shrink_compact hs) (hp.shrink_smooth s) hu x
  have hd' (x : E) := conv_second (hp.shrink_compact hs) (hp.shrink_smooth s) hu x
  have he : fderiv ℝ (piece p s u) = c • fderiv ℝ (conv (shrink p s) u) := by
    ext x v
    have h : fderiv ℝ (piece p s u) x =
        c • fderiv ℝ (conv (shrink p s) u) x :=
      ((hd x).differentiableAt.hasFDerivAt.const_mul c).fderiv
    rw [h]
    rfl
  refine ⟨fun x => ((hd x).const_mul c).differentiableAt, ?_, ?_⟩
  · rw [he]
    exact fun x => ((hd' x).const_smul c).differentiableAt
  · rw [he]
    exact fun x => ((hd' x).differentiableAt.hasFDerivAt.const_smul c).fderiv

theorem Bump.piece_hessian (hp : Bump p) (hs : 0 < s) (hu : Continuous u)
    (hA : 0 ≤ A) (hb : ∀ y, ‖fderiv ℝ (fderiv ℝ p) y‖ ≤ A)
    (x : E) (M : ℝ) :
    ‖fderiv ℝ (fderiv ℝ (piece p s u)) x‖ ≤
      (A/s^Module.finrank ℝ E) * ∫ y in ball x s, |u y - M| := by
  rw [(hp.piece_diff hs hu).2.2 x]
  apply (scalar_norm (s^2/s^Module.finrank ℝ E)
    (fderiv ℝ (fderiv ℝ (conv (shrink p s) u)) x)).le.trans
  rw [Real.norm_of_nonneg (by positivity),
    conv_hessian (hp.shrink_compact hs) (hp.shrink_smooth s) hu x M]
  have hsub : Function.support (fderiv ℝ (fderiv ℝ (shrink p s))) ⊆ ball (0:E) s :=
    (support_fderiv_subset ℝ).trans ((tsupport_fderiv_subset ℝ).trans (hp.shrink_support hs))
  apply (mul_le_mul_of_nonneg_left (conv_bound (u := fun y => u y - M) (hu.sub continuous_const) hsub
    (hp.shrink_bound hA hb s) x) (by positivity : 0 ≤ s^2/s^Module.finrank ℝ E)).trans
  exact le_of_eq (by field_simp)

end InteriorCMA.Poisson
