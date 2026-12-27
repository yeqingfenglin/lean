import PDEWeak.RoughMixed
import PDEWeak.RoughWeak
import PDEWeak.InteriorExtensions
import PDEWeak.RoughNewtonFinish
import PDEWeak.RoughNewtonGradient

/-!
# The rough density estimate of Section 4

The mean of the density root gives a uniform bound for its integral.
The small-scale Green error estimate gives both a Laplacian density and
the bound needed in the annuli. The weak Harnack estimate is derived
from the interior Laplacian bound on a slightly larger ball, before
estimating the real gradient.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open MeasureTheory Metric Set
open scoped ENNReal
open PshLines.FirstPass (ComplexModel)
open InteriorCMA InteriorCMA.Annuli InteriorCMA.Density
noncomputable section
namespace PDEWeak
variable {n : ℕ} {α K m L M U : ℝ}
local notation "X" => ComplexModel n

/-- The distributional Laplacian estimate, the pointwise normalized
Green error bound and the weak Harnack estimate, with constants independent of u and f. -/
theorem rough_laplacian_harnack (o : X) (hn : 2 ≤ n)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L) (M : ℝ) :
    ∃ D H : ℝ, 0 < D ∧ 0 ≤ H ∧ ∀ u f : X → ℝ, Continuous u →
      BTSolution (interiorBall o) u f → GradientBound u (ball o 2) α K →
      IntegrableOn f (ball o 2) volume →
      (∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z) → Lower o (root f) L →
      (⨍ z in ball o 2, root f z) ≤ M →
      LaplacianDensity o (3/2) u (8*((n:ℝ)+1)*D) ∧
      (∀ t, 0 < t → t ≤ 1/8 → ∀ z ∈ ball o (3/2),
        0 ≤ normalized u t z ∧ normalized u t z ≤ D) ∧
      (∀ t, 0 < t → t ≤ 1/8 → ∀ x ∈ ball o 1, WeakHarnack (normalized u t) x H) := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨D,hD,hlap⟩ := RoughContact.laplacian_density_interior o hn hα hα1 K hm hL
    (volume.real (ball o 2) * M)
  obtain ⟨B,hB,hmat⟩ := rough_sobolev_matrix o hn hα hα1 hK hm hL M
  obtain ⟨H,hH,hh⟩ := Rough.harnack_of_matrix o hn hm hL hB
  refine ⟨D,H,hD,hH,?_⟩
  intro u f hu hs grad hf hfloor hl hav
  obtain ⟨⟨U,hU⟩,hw⟩ := hmat u f hu hs grad hf hfloor hl hav
  have hvol : 0 < volume.real (ball o 2) := ENNReal.toReal_pos
    (measure_ball_pos volume o (by norm_num : (0:ℝ) < 2)).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hvol] at hav
  obtain ⟨data,he⟩ := density_root_data hf hs.nonnegative hfloor hL hl
  have hd := grad.one (alpha_positive hn hα)
  have hmix := hs.mixed_data hn hd data
  obtain ⟨hΔ,hv⟩ := hlap u f hu hs grad hf hfloor hl hav
  exact ⟨hΔ,hv,hh u f _ U hu hd data he hmix hU
    (fun t ht ht' => ((hw 2 (by norm_num) (by norm_num)).2 t ht ht').2)⟩

/-- Uniform distributional real Hessian estimate on the original ball.
For each pair of unit real directions this bounds one representative
acting on all test functions. -/
theorem rough_real_hessian (o : X) (hn : 2 ≤ n)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L) (hU : 0 ≤ U) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u f : X → ℝ, BTSolution (interiorBall o) u f →
      (∀ z ∈ ball o 2, |u z| ≤ U) → GradientBound u (ball o 2) α K →
      IntegrableOn f (ball o 2) volume →
      (∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z) → Lower o (root f) L →
      (⨍ z in ball o 2, root f z) ≤ M →
      RoughNewton.BoundedHessian o u C := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨D,H,hD,hH,h⟩ := rough_laplacian_harnack o hn hα hα1 hK hm hL M
  obtain ⟨C,hC,hr⟩ := RoughNewton.hessian_from_newton hn hD.le hH hU
    (show 0 ≤ 8*((n:ℝ)+1)*D by positivity)
  refine ⟨C,hC,?_⟩
  intro u f hs hb grad hf hfloor hl hav
  have hα' := alpha_positive hn hα
  obtain ⟨v,hv,he⟩ := potential_extension hα' hK grad
  have grad' := gradient_congr isOpen_ball he grad
  obtain ⟨hΔ,hw,hh⟩ := h v f hv (hs.congr_potential he) grad' hf hfloor hl hav
  have hb' (z) (hz : z ∈ ball o 2) : |v z| ≤ U := (congrArg abs (he hz)).symm.le.trans (hb z hz)
  have hi : ball o 1 ⊆ ball o 2 := ball_subset_ball (by norm_num)
  have hess := hr o v hv hb' hΔ hw hh
  intro a b ha hb
  obtain ⟨F,hF,hp,hnorm⟩ := hess a b ha hb
  exact ⟨F,hF.congr (he.mono hi),hp,hnorm⟩

/-- Theorem 1.2 on the original open ball. The two constants controlling
the potential and its gradient seminorm can be taken separately. -/
theorem interior_c11_rough (o : X) (hn : 2 ≤ n)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L) (hU : 0 ≤ U) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u f : X → ℝ, BTSolution (interiorBall o) u f →
      (∀ z ∈ ball o 2, |u z| ≤ U) → GradientBound u (ball o 2) α K →
      IntegrableOn f (ball o 2) volume →
      (∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z) → Lower o (root f) L →
      (⨍ z in ball o 2, root f z) ≤ M →
      (∀ z ∈ ball o 1, |u z| + ‖fderiv ℝ u z‖ ≤ C) ∧ GradientBound u (ball o 1) 1 C := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨C,hC,hess⟩ := rough_real_hessian o hn hα hα1 hK hm hL hU M
  refine ⟨C+K+3*U,by positivity,?_⟩
  intro u f hs hb grad hf hfloor hl hav
  have hα' := alpha_positive hn hα
  obtain ⟨v,hv,he⟩ := potential_extension hα' hK grad
  have grad' := gradient_congr isOpen_ball he grad
  have hb' (z) (hz : z ∈ ball o 2) : |v z| ≤ U := (congrArg abs (he hz)).symm.le.trans (hb z hz)
  have hi : ball o 1 ⊆ ball o 2 := ball_subset_ball (by norm_num)
  have h := hess v f (hs.congr_potential he) hb' grad' hf hfloor hl hav
  have hd := (grad'.one hα').mono hi
  constructor
  · intro z hz
    linarith [grad.interior_norm hα'.le hK.le hU hb hz, hb z (hi hz)]
  apply gradient_congr isOpen_ball (he.symm.mono hi)
  refine ⟨fun z hz => grad'.diff z (hi hz),?_⟩
  intro x hx y hy
  rw [Real.rpow_one]
  exact (h.gradient hC hv hd x hx y hy).trans
    (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

end PDEWeak
