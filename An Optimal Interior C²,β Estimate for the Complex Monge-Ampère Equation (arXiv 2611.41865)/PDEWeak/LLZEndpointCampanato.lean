import PDEWeak.LLZCampanato

/-!
# Campanato criterion at an arbitrary interior radius

Rescale the independent variable only. Each quadratic estimate on the
original ball gives a corresponding one for the rescaled function.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric
noncomputable section
namespace PDEWeak.Campanato

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → ℝ} {o x : E} {C r s R β : ℝ}

private theorem rescale_poly (hs : 0 < s)
    (h : Approx v (s • x) (s*r) C) :
    Approx (fun y => v (s • y)) x r C := by
  obtain ⟨a,L,H,hsym,hb⟩ := h
  let T := s • ContinuousLinearMap.id ℝ E
  refine ⟨a,L.comp T,H.bilinearComp T T, fun y z => hsym (T y) (T z),?_⟩
  intro y hy
  have hm : s • y ∈ closedBall (s • x) (s*r) := by
    rw [mem_closedBall, dist_smul₀, Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) hs.le
  have h' := hb _ hm
  rw [← smul_sub] at h'
  exact h'

private theorem rescale_hessian (v : E → ℝ) (s : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y => v (s • y))) x =
      s^2 • fderiv ℝ (fderiv ℝ v) (s • x) := by
  have hd : fderiv ℝ (fun y => v (s • y)) = s • (fun y => fderiv ℝ v (s • y)) :=
    funext fun _ => fderiv_comp_smul s
  have hw : fderiv ℝ (fderiv ℝ (fun y => v (s • y))) x =
      s • fderiv ℝ (fun y => fderiv ℝ v (s • y)) x := by
    rw [hd]
    exact congrFun (fderiv_const_smul_field (𝕜 := ℝ)
      (f := fun y => fderiv ℝ v (s • y)) s) x
  erw [hw, fderiv_comp_smul (f := fderiv ℝ v), smul_smul, sq]

/-- Uniform quadratic approximation at all scales implies the real Hessian
seminorm bound on the prescribed ball. -/
theorem of_approx_radius_full (o : E) (hs : 0 < s) (hβ : 0 < β) (hC : 0 < C) (hR : 0 < R) :
    ∃ D : ℝ, 0 < D ∧ ∀ v : E → ℝ,
      (∀ x ∈ ball o s, ∀ r, 0 < r → r ≤ R → Approx v x r (C*r^(2+β))) →
      ContDiffOn ℝ 2 v (ball o s) ∧ ∀ x ∈ ball o s, ∀ y ∈ ball o s,
        ‖fderiv ℝ (fderiv ℝ v) y - fderiv ℝ (fderiv ℝ v) x‖ ≤ D * dist y x ^ β := by
  obtain ⟨D,hD,h⟩ := of_approx (s⁻¹ • o) hβ (show 0 < C*s^(2+β) by positivity)
    (div_pos hR hs)
  refine ⟨D*(s⁻¹)^β / s^2,by positivity,?_⟩
  intro v hv
  have hv' (x : E) (hx : x ∈ ball (s⁻¹ • o) 1) (r : ℝ) (hr : 0 < r) (hrR : r ≤ R/s) :
      Approx (fun y => v (s • y)) x r (C*s^(2+β)*r^(2+β)) := by
    have he : s • x ∈ ball o s := by
      have ht := mul_lt_mul_of_pos_left (mem_ball.mp hx) hs
      rw [← Real.norm_of_nonneg hs.le, ← dist_smul₀, Real.norm_of_nonneg hs.le, smul_inv_smul₀ hs.ne',
        mul_one] at ht
      exact ht
    rw [mul_assoc, ← Real.mul_rpow hs.le hr.le]
    apply rescale_poly hs
    exact hv _ he _ (mul_pos hs hr) (by rw [mul_comm]; exact (le_div_iff₀ hs).mp hrR)
  have hm (x : E) (hx : x ∈ ball o s) : s⁻¹ • x ∈ ball (s⁻¹ • o) 1 := by
    rw [mem_ball, dist_smul₀, Real.norm_of_nonneg (inv_pos.mpr hs).le, inv_mul_lt_iff₀ hs,
      mul_one]
    exact hx
  constructor
  · have hc : ContDiffOn ℝ 2 (fun x : E => v (s • (s⁻¹ • x))) (ball o s) :=
      (h _ hv').1.comp (f := fun x : E => s⁻¹ • x)
        (contDiff_const.smul contDiff_id).contDiffOn (fun _ hx => hm _ hx)
    simpa only [smul_inv_smul₀ hs.ne'] using hc
  intro x hx y hy
  have aux {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : F) :
      ‖s^2 • u‖ = ‖s^2‖ * ‖u‖ := norm_smul _ _
  have hb := (h _ hv').2 _ (hm x hx) _ (hm y hy)
  erw [rescale_hessian, rescale_hessian, smul_inv_smul₀ hs.ne', smul_inv_smul₀ hs.ne',
    ← smul_sub (s^2) (fderiv ℝ (fderiv ℝ v) y) (fderiv ℝ (fderiv ℝ v) x), aux (F := Hess E), Real.norm_of_nonneg (sq_nonneg _), dist_smul₀,
    Real.norm_of_nonneg (inv_pos.mpr hs).le, Real.mul_rpow (inv_pos.mpr hs).le dist_nonneg] at hb
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hs), mul_comm _ (s^2), mul_assoc D]
  exact hb

theorem of_approx_radius (o : E) (hs : 0 < s) (hβ : 0 < β) (hC : 0 < C) (hR : 0 < R) :
    ∃ D : ℝ, 0 < D ∧ ∀ v : E → ℝ,
      (∀ x ∈ ball o s, ∀ r, 0 < r → r ≤ R → Approx v x r (C*r^(2+β))) →
      ∀ x ∈ ball o s, ∀ y ∈ ball o s,
        ‖fderiv ℝ (fderiv ℝ v) y - fderiv ℝ (fderiv ℝ v) x‖ ≤ D * dist y x ^ β := by
  obtain ⟨D,hD,h⟩ := of_approx_radius_full o hs hβ hC hR
  exact ⟨D,hD,fun v hv => (h v hv).2⟩

end PDEWeak.Campanato
