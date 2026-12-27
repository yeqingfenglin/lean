import InteriorCMA.Blocks
import InteriorCMA.Annuli

/-!
# A uniform rectangular increment estimate from weak Harnack

A compact convolution gives each dyadic potential. Its Hessian
annihilates constants, so the mean deficit in (4.17) bounds its norm.
-/

set_option autoImplicit false
set_option maxHeartbeats 1900000
open Metric Set MeasureTheory Filter Laplacian
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace InteriorCMA.Poisson
open InteriorCMA.Annuli
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {o x : E} {p u v : E → ℝ} {n : ℕ} {s H A M U : ℝ}

theorem piece_estimate (hp : Bump p) (hA : 0 ≤ A)
    (hb : ∀ y, ‖fderiv ℝ (fderiv ℝ p) y‖ ≤ A)
    (hc : Continuous v) (hv : ∀ z ∈ ball x (1/4), 0 ≤ v z ∧ v z ≤ M)
    (hh : WeakHarnack v x H) (hs : 0 < s) (hs1 : s ≤ 1/8) :
    ‖fderiv ℝ (fderiv ℝ (piece p s v)) x‖ ≤
      A * volume.real (ball (0:E) 1) * H * (upper v x (2*s) - upper v x (s/2) + s^2) := by
  apply (hp.piece_hessian hs hc hA hb x (upper v x (2*s))).trans
  have he : (∫ y in ball x s, |v y - upper v x (2*s)|) =
      ∫ y in ball x s, upper v x (2*s) - v y := by
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    have hh := (upper_bounds hv (by positivity : 0 < 2*s) (by linarith)).2.2 y
      (ball_subset_ball (by linarith) hy)
    exact (abs_sub_comm _ _).trans (abs_of_nonneg (sub_nonneg.mpr hh))
  rw [he]
  have h := mul_le_mul_of_nonneg_left (hh s hs hs1)
    (show 0 ≤ volume.real (ball x s) from measureReal_nonneg)
  rw [← smul_eq_mul, measure_smul_setAverage _ measure_ball_lt_top.ne, volume_scaling x hs] at h
  apply (mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ A/s^Module.finrank ℝ E)).trans
  exact le_of_eq (by field_simp)

theorem piece_sum (hp : Bump p) (hA : 0 ≤ A)
    (hb : ∀ y, ‖fderiv ℝ (fderiv ℝ p) y‖ ≤ A)
    (hH : 0 ≤ H) (hc : Continuous v)
    (hv : ∀ x ∈ ball o 1, ∀ z ∈ ball x (1/4), 0 ≤ v z ∧ v z ≤ M)
    (hh : ∀ x ∈ ball o 1, WeakHarnack v x H) (N : ℕ) :
    Rect (fun x => ∑ j ∈ Finset.range N, piece p (scale j) v x) o
      (A * volume.real (ball (0:E) 1) * H * (2*M+1/48)) := by
  apply rect_sum (F := fun j => piece p (scale j) v) N
    (fun j => (hp.piece_diff (scale_bounds j).1 hc).1)
    (fun j => (hp.piece_diff (scale_bounds j).1 hc).2.1)
  intro x hx
  let F (j : ℕ) := ‖fderiv ℝ (fderiv ℝ (piece p (scale j) v)) x‖
  let P (j : ℕ) := upper v x (2*scale j)
  have hu (j : ℕ) : 0 ≤ P j ∧ P j ≤ M := by
    obtain ⟨hs,hs1⟩ := scale_bounds j
    obtain ⟨hl,hu,_⟩ := upper_bounds (hv _ hx) (by positivity : 0 < 2*scale j) (by linarith)
    exact ⟨hl,hu⟩
  have hF (j : ℕ) : |F j| = F j := abs_of_nonneg (norm_nonneg (fderiv ℝ (fderiv ℝ (piece p (scale j) v)) x))
  have ht := telescoping (F := F) (by positivity : 0 ≤ A*volume.real (ball (0:E) 1)*H)
    hu (fun j => by
      have hscale : 2*scale (j+2) = scale j/2 := by
        rw [scale_succ (j+1), scale_succ j]
        ring
      rw [hF]
      unfold F P
      rw [hscale]
      exact piece_estimate hp hA hb hc (hv _ hx) (hh _ hx)
        (scale_bounds j).1 (scale_bounds j).2) N
  simp only [hF] at ht
  exact ht

theorem fixed_rect (hp : Bump p) (hA : 0 ≤ A)
    (hb : ∀ y, ‖fderiv ℝ (fderiv ℝ p) y‖ ≤ A)
    (hu : Continuous u) (hU : ∀ z ∈ ball o 2, |u z| ≤ U) :
    Rect (piece p (1/8) u) o (A*volume.real (ball (0:E) 1)*U) := by
  obtain ⟨h₁,h₂,_⟩ := hp.piece_diff (by norm_num : (0:ℝ) < 1/8) hu
  apply rect_of_derivatives h₁ h₂
  intro x hx
  have hs : (0:ℝ) < 1/8 := by norm_num
  apply (hp.piece_hessian hs hu hA hb x 0).trans
  simp only [sub_zero]
  have h : (∫ z in ball x (1/8), |u z|) ≤ volume.real (ball x (1/8))*U := by
    rw [← smul_eq_mul, ← setIntegral_const]
    apply setIntegral_mono_on _ (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball
    · intro z hz
      apply hU
      apply mem_ball.mpr
      linarith [dist_triangle z x o, mem_ball.mp hx,mem_ball.mp hz]
    · exact (hu.abs.continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  rw [volume_scaling x hs] at h
  apply (mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ A/(1/8)^Module.finrank ℝ E)).trans
  exact le_of_eq (by field_simp)

end InteriorCMA.Poisson
