import PDEWeak.LLZReferenceJets

/-!
# Constant boundary reference on the unit ball

The reference agrees with the original potential through radius 3/4.
Its complex Hessian dominates that of the original potential throughout
the closed unit ball. If the C² norm and Lipschitz seminorm of the real
Hessian are bounded by B, the determinant and its Lipschitz seminorm
are bounded by a dimensional constant times B^n.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Metric Set InteriorCMA
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
open scoped ComplexOrder
noncomputable section
namespace PDEWeak
variable {n : ℕ} {v : ComplexModel n → ℝ} {x : ComplexModel n} {B b : ℝ}
local notation "X" => ComplexModel n

namespace LLZReference

def reference (B : ℝ) (v : X → ℝ) := B • extension (B⁻¹ • v)

private theorem scaled_norm (hB : 0 < B) (F : Bilinear n) : ‖B⁻¹ • F‖ = B⁻¹ * ‖F‖ := by
  have aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : E) :
      ‖B⁻¹ • z‖ = B⁻¹ * ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hB).le]
  exact aux F

private theorem scaled_sub_norm (hB : 0 < B) (F G : Bilinear n) :
    ‖B⁻¹ • F - B⁻¹ • G‖ = B⁻¹ * ‖F-G‖ :=
  (congrArg norm (smul_sub B⁻¹ F G).symm).trans (scaled_norm hB _)

theorem scaled_size (hB : 0 < B)
    (h : |v x| + ‖fderiv ℝ v x‖ + ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ B) :
    |(B⁻¹ • v) x| + ‖fderiv ℝ (B⁻¹ • v) x‖ +
      ‖fderiv ℝ (fderiv ℝ (B⁻¹ • v)) x‖ ≤ 1 := by
  have he := fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ v) B⁻¹
  rw [fderiv_const_smul_field, he]
  simp only [Pi.smul_apply, smul_eq_mul, scaled_norm hB, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hB).le,
    abs_mul, abs_of_pos (inv_pos.mpr hB), ← mul_add, inv_mul_le_iff₀ hB, mul_one]
  exact h

theorem scaled_lipschitz (hB : 0 < B) {y : X}
    (h : ‖fderiv ℝ (fderiv ℝ v) y - fderiv ℝ (fderiv ℝ v) x‖ ≤ B * dist y x) :
    ‖fderiv ℝ (fderiv ℝ (B⁻¹ • v)) y - fderiv ℝ (fderiv ℝ (B⁻¹ • v)) x‖ ≤ dist y x := by
  have he := fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ v) B⁻¹
  rw [fderiv_const_smul_field, he]
  simp only [Pi.smul_apply, scaled_sub_norm hB, inv_mul_le_iff₀ hB]
  exact h

theorem reference_det (B : ℝ) (hv : ContDiffAt ℝ 2 v x) :
    (complexHessian (reference B v) x).det.re =
      B^n * (complexHessian (extension (B⁻¹ • v)) x).det.re := by
  have hu : ContDiffAt ℝ 2 (B⁻¹ • v) x := contDiffAt_const.smul hv
  have he : ContDiffAt ℝ 2 (extension (B⁻¹ • v)) x := hu.add (correction_smooth hu)
  rw [reference, complexHessian_smul he B, Matrix.det_smul, Fintype.card_fin,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem reference_spec (hB : 0 < B)
    (hv : ∀ x ∈ closedBall 0 1, ContDiffAt ℝ 2 v x)
    (hp : ∀ x ∈ closedBall 0 1, (complexHessian v x).PosDef)
    (hd : ∀ x ∈ closedBall 0 1, b ≤ (complexHessian v x).det.re)
    (hs : ∀ x ∈ closedBall 0 1, |v x| + ‖fderiv ℝ v x‖ + ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ B) :
    (∀ x ∈ closedBall 0 1, ContDiffAt ℝ 2 (reference B v) x) ∧
    (∀ x ∈ closedBall 0 1, (complexHessian (reference B v) x).PosDef) ∧
    (∀ x ∈ closedBall 0 1, b ≤ (complexHessian (reference B v) x).det.re) ∧
    EqOn (reference B v) v (closedBall 0 (3/4)) ∧
    EqOn (reference B v) (fun _ => B * (ρ 1 + 3)) (sphere 0 1) := by
  let u := B⁻¹ • v
  let h := B • correction u
  have he : reference B v = v + h := by
    unfold reference extension
    rw [smul_add, smul_inv_smul₀ hB.ne']
  have hu (x) (hx : x ∈ closedBall (0:X) 1) : ContDiffAt ℝ 2 u x :=
    contDiffAt_const.smul (hv _ hx)
  have hh (x) (hx : x ∈ closedBall (0:X) 1) : ContDiffAt ℝ 2 h x :=
    contDiffAt_const.smul (correction_smooth (hu _ hx))
  have hval (x) (hx : x ∈ closedBall (0:X) 1) : |u x| ≤ 1 := by
    have h' : |u x| + ‖fderiv ℝ u x‖ + ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 1 :=
      scaled_size hB (hs _ hx)
    linarith [norm_nonneg (fderiv ℝ u x), norm_nonneg (fderiv ℝ (fderiv ℝ u) x)]
  have hpsd (x) (hx : x ∈ closedBall (0:X) 1) : (complexHessian h x).PosSemidef := by
    have h' : |u x| + ‖fderiv ℝ u x‖ + ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 1 :=
      scaled_size hB (hs _ hx)
    have hH : ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 1 := by
      linarith [norm_nonneg (fderiv ℝ u x), abs_nonneg (u x)]
    rw [show h = B • correction u from rfl, complexHessian_smul (correction_smooth (hu _ hx))]
    exact (correction_psd (hu _ hx) hH).smul (by exact_mod_cast hB.le)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [he]
    exact (hv _ hx).add (hh _ hx)
  · intro x hx
    rw [he, complexHessian_add (hv _ hx) (hh _ hx)]
    exact (hp _ hx).add_posSemidef (hpsd _ hx)
  · intro x hx
    rw [he, complexHessian_add (hv _ hx) (hh _ hx)]
    exact (hd _ hx).trans (det_re_add_ge (hp _ hx) (hpsd _ hx))
  · intro x hx
    have h1 := hval x (closedBall_subset_closedBall (by norm_num) hx)
    change B * extension u x = v x
    rw [extension_inside hx h1]
    exact mul_inv_cancel_left₀ hB.ne' _
  · intro x hx
    change B * extension u x = B * (ρ 1 + 3)
    rw [extension_sphere hx (hval x (sphere_subset_closedBall hx))]

end LLZReference
open LLZReference

/-- A positive determinant floor can be preserved when the outer
boundary data are replaced by a constant. -/
theorem llz_reference (_hb : 0 < b)
    (hv : ∀ x ∈ closedBall 0 1, ContDiffAt ℝ 2 v x)
    (hp : ∀ x ∈ closedBall 0 1, (complexHessian v x).PosDef)
    (hd : ∀ x ∈ closedBall 0 1, b ≤ (complexHessian v x).det.re) :
    ∃ (w : X → ℝ) (c : ℝ), (∀ x ∈ closedBall 0 1, ContDiffAt ℝ 2 w x) ∧
      (∀ x ∈ closedBall 0 1, (complexHessian w x).PosDef) ∧
      (∀ x ∈ closedBall 0 1, b ≤ (complexHessian w x).det.re) ∧
      EqOn w v (closedBall 0 (3/4)) ∧ EqOn w (fun _ => c) (sphere 0 1) := by
  let F (x : X) := |v x| + ‖fderiv ℝ v x‖ + ‖fderiv ℝ (fderiv ℝ v) x‖
  have hc : ContinuousOn F (closedBall (0:X) 1) := by
    intro x hx
    have h := hv _ hx
    have h' := h.fderiv_right (m := 1) (by norm_num)
    exact ((h.continuousAt.abs.add h'.continuousAt.norm).add
      (h'.fderiv_right (m := 0) (by norm_num)).continuousAt.norm).continuousWithinAt
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0:X) 1).exists_bound_of_continuousOn hc
  have hB : 0 < max 1 A := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨_, _, reference_spec hB hv hp hd ?_⟩
  intro x hx
  exact (le_abs_self (F x)).trans ((hA _ hx).trans (le_max_right _ _))

/-- A dimensional constant controls both the size and the Lipschitz
seminorm of the new density, with the homogeneity B^n. -/
theorem llz_reference_quantitative (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : ComplexModel n → ℝ) (B b : ℝ), 1 ≤ B → 0 < b →
    (∀ x ∈ closedBall 0 1, ContDiffAt ℝ 2 v x) →
    (∀ x ∈ closedBall 0 1, (complexHessian v x).PosDef) →
    (∀ x ∈ closedBall 0 1, b ≤ (complexHessian v x).det.re) →
    (∀ x ∈ closedBall 0 1, |v x| + ‖fderiv ℝ v x‖ + ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ B) →
    (∀ x ∈ closedBall 0 1, ∀ y ∈ closedBall 0 1,
      ‖fderiv ℝ (fderiv ℝ v) y - fderiv ℝ (fderiv ℝ v) x‖ ≤ B * dist y x) →
    ∃ (w : ComplexModel n → ℝ) (c : ℝ), (∀ x ∈ closedBall 0 1, ContDiffAt ℝ 2 w x) ∧
      (∀ x ∈ closedBall 0 1, (complexHessian w x).PosDef) ∧
      (∀ x ∈ closedBall 0 1, b ≤ (complexHessian w x).det.re) ∧
      EqOn w v (closedBall 0 (3/4)) ∧ EqOn w (fun _ => c) (sphere 0 1) ∧
      (∀ x ∈ closedBall 0 1, |(complexHessian w x).det.re| ≤ C*B^n) ∧
      ∀ x ∈ closedBall 0 1, ∀ y ∈ closedBall 0 1,
        |(complexHessian w y).det.re - (complexHessian w x).det.re| ≤ C*B^n * dist y x := by
  obtain ⟨C,hC,h⟩ := normalized_bounds n
  refine ⟨C,hC,?_⟩
  intro v B b hB _ hv hp hd hs hl
  have hB' : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨hc,hp',hd',he,hc'⟩ := reference_spec hB' hv hp hd hs
  refine ⟨_, _, hc, hp', hd', he, hc', ?_⟩
  obtain ⟨hsize, hlip⟩ := h (B⁻¹ • v) (fun x hx => contDiffAt_const.smul (hv x hx))
    (fun x hx => scaled_size hB' (hs x hx))
    (fun x hx y hy => scaled_lipschitz hB' (hl x hx y hy))
  constructor
  · intro x hx
    rw [reference_det B (hv x hx), abs_mul, abs_of_pos (pow_pos hB' n), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hsize x hx) (by positivity)
  intro x hx y hy
  rw [reference_det B (hv x hx), reference_det B (hv y hy), ← mul_sub, abs_mul,
    abs_of_pos (pow_pos hB' n), mul_comm C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hlip x hx y hy) (by positivity)

end PDEWeak
