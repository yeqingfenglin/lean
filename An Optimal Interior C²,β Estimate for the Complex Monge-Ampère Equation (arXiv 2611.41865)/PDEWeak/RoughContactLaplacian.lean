import PDEWeak.RoughContactPropositions
import PDEWeak.RoughLaplacian

/-!
# Proposition 4.3

Use the same constant for the entire range of radii and the
distributional Laplacian, with the factor 8(n+1) of the paper.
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

/-- Proposition 4.3, for locally defined data and the closed upper
endpoint t = 1/2. The constant is independent of the centre. -/
theorem proposition_4_3 (hn : 2 ≤ n)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1) (K : ℝ) (hm : 0 < m)
    (hL : 0 ≤ L) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (o : X) (u f : X → ℝ),
      BTSolution (interiorBall o) u f → GradientBound u (ball o 2) α K →
      IntegrableOn f (ball o 2) volume →
      (∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z) → Lower o (root f) L →
      (⨍ z in ball o 2, root f z) ≤ M →
      (∀ t, 0 < t → t ≤ 1/2 → ∀ x ∈ ball o 1,
        0 ≤ error u (green u) t x ∧ error u (green u) t x ≤ C*t^2) ∧
      LaplacianDensity o 1 u (8*((n:ℝ)+1)*C) := by
  let _ : NeZero n := ⟨by omega⟩
  let I := volume.real (ball (0:X) 2)*M
  let B := max 1 ((n:ℝ)*K)
  have P := bounds hn hα hα1 hm
    (zero_lt_one.trans_le (le_max_left 1 (rootUpper n (1/2) L I)))
    (Rough.correction_nonneg n hL) (le_max_left 1 ((n:ℝ)*K))
  obtain ⟨C,hC,h⟩ := small_scales hn hα hα1 K hm hL I (show (0:ℝ) < 1/2 by norm_num)
  let E := max C (B*(1/4:ℝ)^(-(1-α)))
  refine ⟨E,hC.trans_le (le_max_left _ _),?_⟩
  intro o u f hs grad hf hflo hl hav
  have hpos := alpha_positive hn hα
  obtain ⟨v,hv,he⟩ := extend hpos grad
  have hd := gradient_congr isOpen_ball he grad
  have hs' := hs.congr_potential he
  have hi := mass_of_mean hav
  have s := prepare hv hn hpos hm hL hs' hd hf hflo hl hi
  have hsml := h o v f hv hs' hd hf hflo hl hi
  rw [show (2:ℝ)-2*(1/2)=1 by norm_num, show (1:ℝ)/2/2=1/4 by norm_num] at hsml
  have hq (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1/2) (x : X) (hx : x ∈ ball o 1) :
      0 ≤ error v (green v) t x ∧ error v (green v) t x ≤ E*t^2 := by
    rcases le_total t (1/4) with hsmall | hlarge
    · obtain ⟨hl,hu⟩ := hsml t ht hsmall x hx
      exact ⟨hl, hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg t))⟩
    have hpt := (P.scales s.laws s.grad s.estimate).point t ht ht' x (ball_subset_closedBall hx)
    have hu := P.large hpt.2.1 one_pos le_rfl hlarge
    rw [Real.one_rpow, one_mul] at hu
    exact ⟨hpt.1,hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg t))⟩
  constructor
  · intro t ht ht' x hx
    rw [error_eq he ht ht' (ball_subset_closedBall hx)]
    exact hq t ht ht' x hx
  · apply laplacian_congr_ball _ he (by norm_num)
    apply laplacian_density hv (by norm_num)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with t ht
    exact hq t ht.1 ht.2.le

end PDEWeak.RoughContact
