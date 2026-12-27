import PDEWeak.RoughContactOrigin
import PDEWeak.RoughContactZoom
import InteriorCMA.LaplaceDensity

/-!
# Uniform quadratic error and distributional Laplacian on interior balls

A chart of scale a gives the required bound through t = a/2 on
B(2-2a). At a = 1/4 this also gives the uniform bound for vₜ on B(3/2).
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Filter Metric Set MeasureTheory InteriorCMA InteriorCMA.Density
open scoped Topology ComplexOrder ContDiff MatrixOrder ENNReal
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian complexHessian_add complexHessian_smul)
noncomputable section
namespace PDEWeak.RoughContact
variable {n : ℕ} {o x p : ComplexModel n} {u f g : ComplexModel n → ℝ}
  {a b c h t r m K κ θ M G D L I α δ A : ℝ}
local notation "X" => ComplexModel n
open InteriorCMA.Annuli

theorem small_scales (hn : 2 ≤ n)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1) (K : ℝ)
    (hm : 0 < m) (hL : 0 ≤ L) (I : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (o : X) (u f : X → ℝ), Continuous u →
      BTSolution (interiorBall o) u f → GradientBound u (ball o 2) α K →
      IntegrableOn f (ball o 2) volume →
      (∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z) → Lower o (root f) L →
      (∫ z in ball o 2, root f z) ≤ I →
      ∀ t, 0 < t → t ≤ a/2 → ∀ p ∈ ball o (2-2*a),
        0 ≤ green u t p - u p ∧ green u t p - u p ≤ C*t^2 := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨C,hC,h⟩ := origin hn hα hα1 (a^(-(1-α))*K) hm
    (show 0 ≤ a^2*L by positivity) ((a⁻¹)^(2*n)*I)
  refine ⟨C,hC,?_⟩
  intro o u f hu hs grad hf hflo hl hi t ht ht' p hp
  obtain ⟨hv,hsol,hg,hf',hb,hl',hi'⟩ :=
    zoom_data hu hs grad hf hflo hl hi hm hL ha hp
  have hr : t/a ≤ 1/2 := (div_le_iff₀ ha).mpr (by linarith)
  obtain ⟨h₁,h₂⟩ := h 0 _ _ hv hsol hg hf' hb hl' hi' (t/a) (by positivity) hr
  have hid := error_zoom u p 0 ha (t/a)
  rw [mul_div_cancel₀ _ ha.ne', smul_zero, add_zero] at hid
  rw [hid] at h₁ h₂
  rw [inv_mul_le_iff₀ (by positivity : 0 < a^2)] at h₂
  exact ⟨nonneg_of_mul_nonneg_right h₁ (by positivity), h₂.trans_eq (by field_simp)⟩

theorem laplacian_density_interior (o : X)
    (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (K : ℝ) (hm : 0 < m) (hL : 0 ≤ L) (I : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u f : X → ℝ, Continuous u →
      BTSolution (interiorBall o) u f → GradientBound u (ball o 2) α K →
      IntegrableOn f (ball o 2) volume →
      (∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z) → Lower o (root f) L →
      (∫ z in ball o 2, root f z) ≤ I →
      LaplacianDensity o (3/2) u (8*((n:ℝ)+1)*C) ∧
        ∀ t, 0 < t → t ≤ 1/8 → ∀ z ∈ ball o (3/2),
          0 ≤ normalized u t z ∧ normalized u t z ≤ C := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨B,hB,h⟩ := small_scales hn hα hα1 K hm hL I (show (0:ℝ) < 1/4 by norm_num)
  refine ⟨B,hB,?_⟩
  intro u f hu hs grad hf hflo hl hi
  have hh := h o u f hu hs grad hf hflo hl hi
  rw [show (2:ℝ)-2*(1/4)=3/2 by norm_num, show (1:ℝ)/4/2=1/8 by norm_num] at hh
  constructor
  · apply laplacian_density hu (by norm_num)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/8)] with t ht
    exact hh t ht.1 ht.2.le
  intro t ht ht' z hz
  obtain ⟨hl,hu'⟩ := hh t ht ht' z hz
  exact ⟨div_nonneg hl (sq_nonneg _), (div_le_iff₀ (sq_pos_of_pos ht)).mpr hu'⟩

end PDEWeak.RoughContact
