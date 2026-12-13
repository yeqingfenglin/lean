import PshLines.FirstPass.SmoothPshHessian
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Matrix and contact lemmas for weak mean field solutions

The perturbation of a touching function uses positivity in the Hermitian
subspace and continuity of the complex Hessian. A spectral inequality
bounds the determinant in the gradient estimate for the parabolic problem.
These local lemmas share the InteriorCMA namespace for compatibility.

The openness argument adapts KEBall.DirichletPositiveMatrix from
HongyuChern/KE-ball-symmetry-lean, revision 5f23b1b.
Copyright 2026 The KE-Ball Symmetry Lean formalization contributors.
Licensed under the Apache License, Version 2.0. See LICENSE-KE-ball.txt.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
open Filter Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff Matrix Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere

noncomputable section
namespace InteriorCMA

abbrev Herm (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- All Hermitian matrices in an open neighborhood of a positive-definite
matrix are positive definite. -/
theorem open_posDef {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) :
    ∃ U : Set (Matrix (Fin n) (Fin n) ℂ), IsOpen U ∧ A ∈ U ∧
      ∀ B ∈ U, B.IsHermitian → B.PosDef := by
  let E := EuclideanSpace ℂ (Fin n)
  let q (p : Matrix (Fin n) (Fin n) ℂ × E) :=
    (star p.2.ofLp ⬝ᵥ (p.1 *ᵥ p.2.ofLp)).re
  have hCoord (i : Fin n) : Continuous (fun p : Matrix (Fin n) (Fin n) ℂ × E => p.2.ofLp i) :=
    (EuclideanSpace.proj i).continuous.comp continuous_snd
  have hEntry (i j : Fin n) : Continuous (fun p : Matrix (Fin n) (Fin n) ℂ × E => p.1 i j) := by
    exact (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  have hC : Continuous q := by
    unfold q
    apply Complex.continuous_re.comp
    simp only [dotProduct, Matrix.mulVec]
    exact continuous_finsetSum _ fun i _ => ((continuous_star.comp (hCoord i))).mul
      (continuous_finsetSum _ fun j _ => (hEntry i j).mul (hCoord j))
  let O := {p | 0 < q p}
  have hO : IsOpen O := isOpen_lt continuous_const hC
  let S := sphere (0 : E) 1
  have hS : IsCompact S := isCompact_sphere _ _
  have hAO : ({A} : Set (Matrix (Fin n) (Fin n) ℂ)) ×ˢ S ⊆ O := by
    rintro ⟨B, z⟩ ⟨hB, hz⟩
    have he : B = A := hB
    subst B
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hz0 : z.ofLp ≠ 0 := by
      intro h
      have : z = 0 := WithLp.ofLp_injective 2 h
      simp [this] at hz1
    have hp := hA.dotProduct_mulVec_pos hz0
    exact (RCLike.pos_iff.mp hp).1
  obtain ⟨U, V, hU, _, hAU, hSV, hUV⟩ := generalized_tube_lemma isCompact_singleton hS hO hAO
  refine ⟨U, hU, hAU (mem_singleton A), fun B hB hH => ?_⟩
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hH
  intro z hz
  let v : E := WithLp.toLp 2 z
  have hv0 : v ≠ 0 := fun h => hz (WithLp.toLp_injective 2 h)
  let a := ‖v‖
  have ha : 0 < a := norm_pos_iff.mpr hv0
  let w := a⁻¹ • v
  have hw : w ∈ S := by
    apply mem_sphere_zero_iff_norm.mpr
    rw [show ‖w‖ = ‖a⁻¹‖ * a from norm_smul _ _, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
      inv_mul_cancel₀ ha.ne']
  have hpos : 0 < q (B, w) := hUV ⟨hB, hSV hw⟩
  have hwEq : w.ofLp = (a⁻¹ : ℂ) • z := by
    ext i
    change a⁻¹ • z i = (a⁻¹ : ℂ) • z i
    rw [Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]
  rw [show q (B, w) = (star w.ofLp ⬝ᵥ (B *ᵥ w.ofLp)).re from rfl,
    hwEq, star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct] at hpos
  simp only [smul_eq_mul, ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hpos
  have hRe : 0 < (star z ⬝ᵥ (B *ᵥ z)).re :=
    pos_of_mul_pos_right (pos_of_mul_pos_right hpos (inv_nonneg.mpr ha.le)) (inv_nonneg.mpr ha.le)
  exact RCLike.pos_iff.mpr ⟨hRe, hH.im_star_dotProduct_mulVec_self z⟩


variable {n : ℕ}
local notation "X" => ComplexModel n

/-- Unnormalised translated quadratic perturbation. -/
noncomputable def tilt (ψ : X → ℝ) (p : X) (b c : ℝ) (z : X) : ℝ :=
  ψ z - b*dist z p ^ 2 - c

theorem tilt_hessian {ψ : X → ℝ} {x : X} (hψ : ContDiffAt ℝ 2 ψ x)
    (p : X) (b c : ℝ) :
    ContDiffAt ℝ 2 (tilt ψ p b c) x ∧
    complexHessian (tilt ψ p b c) x = complexHessian ψ x - b • (1 : Herm n) := by
  let q (z : X) := ‖z-p‖ ^ 2
  have hq : ContDiffAt ℝ 2 q x :=
    ((show ContDiff ℝ 2 (fun z : X => ‖z‖ ^ 2) from contDiff_norm_sq ℝ).comp
      (contDiff_id.sub contDiff_const)).contDiffAt
  have hH : complexHessian q x = 1 := by
    rw [← complexHessian_norm_sq (x-p)]
    have ht := iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := fun z : X => ‖z‖ ^ 2) 2 p x
    funext i j
    simp only [complexHessian, PshLines.realHessian, q, ht]
  have he : tilt ψ p b c = (ψ + (-b) • q) + (fun _ => -c) := by
    ext z
    simp [tilt, q, dist_eq_norm, sub_eq_add_neg]
  have hq' : ContDiffAt ℝ 2 ((-b) • q) x := hq.const_smul (-b)
  have hsum : ContDiffAt ℝ 2 (ψ + (-b) • q) x := hψ.add hq'
  rw [he]
  refine ⟨hsum.add contDiffAt_const, ?_⟩
  rw [complexHessian_add hsum contDiffAt_const, complexHessian_const, add_zero,
    complexHessian_add hψ hq', complexHessian_smul hq, hH, Complex.ofReal_neg,
    neg_smul, sub_eq_add_neg]
  rfl

theorem hessian_continuous_at {ψ : X → ℝ} {x : X} (hψ : ContDiffAt ℝ 2 ψ x) :
    ContinuousAt (complexHessian ψ) x := by
  have hd := (hψ.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv (by norm_num)
  have h (a b : X) : ContinuousAt (fun z => PshLines.realHessian ψ z a b) x := by
    simp only [PshLines.realHessian_eq_fderiv]
    exact (hd.clm_apply continuousAt_const).clm_apply continuousAt_const
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  unfold complexHessian
  exact ((Complex.continuous_ofReal.continuousAt.comp ((h _ _).add (h _ _))).div_const _).add
    ((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
      ((h _ _).sub (h _ _)))).div_const _)

/-- A strict excess of the determinant persists under a small positive
subtraction from the Hessian and a small movement of the point. -/
theorem strict_nearby {ψ f : X → ℝ} {x : X} (hψ : ContDiffAt ℝ 2 ψ x)
    (hpos : (complexHessian ψ x).PosDef) (hf : UpperSemicontinuousAt f x)
    (hstrict : f x < (complexHessian ψ x).det.re) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 ψ z ∧
      (complexHessian ψ z - b • (1 : Herm n)).PosDef ∧
      f z < (complexHessian ψ z - b • (1 : Herm n)).det.re := by
  let H (p : X × ℝ) := complexHessian ψ p.1 - p.2 • (1 : Herm n)
  have he : H (x,0) = complexHessian ψ x := by simp [H]
  have h₁ : ContinuousAt (fun p : X × ℝ => complexHessian ψ p.1) (x,0) :=
    (hessian_continuous_at hψ).comp (f := Prod.fst) (x := (x,(0:ℝ))) continuousAt_fst
  have h₂ : ContinuousAt (fun p : X × ℝ => p.2 • (1 : Herm n)) (x,0) :=
    continuousAt_snd.smul continuousAt_const
  have hH : ContinuousAt H (x,0) := h₁.sub h₂
  have hd : ContinuousAt (fun p => (H p).det.re) (x,0) :=
    Complex.continuous_re.continuousAt.comp (continuous_id.matrix_det.continuousAt.comp hH)
  obtain ⟨V,hV,hxV,hPV⟩ := open_posDef hpos
  obtain ⟨a,hfa,had⟩ := exists_between hstrict
  have hev : ∀ᶠ p in 𝓝 (x,(0:ℝ)), H p ∈ V ∧ a < (H p).det.re :=
    (hH.eventually (hV.eventually_mem (he.symm ▸ hxV))).and
      (hd.eventually (lt_mem_nhds (by simpa only [he] using had : a < (H (x,0)).det.re)))
  obtain ⟨U,hU,W,hW,hUW⟩ := mem_nhds_prod_iff.mp hev
  obtain ⟨b,hbW,hb⟩ := ((show ∀ᶠ b in 𝓝 (0:ℝ), b ∈ W from hW).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin |>.exists
  refine ⟨b,hb,?_⟩
  filter_upwards [hψ.eventually (by norm_num), hf a hfa, hU] with z hz hzf hzU
  have hzH : H (z,b) ∈ V ∧ a < (H (z,b)).det.re := hUW ⟨hzU,hbW⟩
  refine ⟨hz,hPV _ hzH.1 ?_, hzf.trans hzH.2⟩
  exact (complexHessian_isHermitian hz).sub (Matrix.isHermitian_one.smul
    (show IsSelfAdjoint b from rfl))

open Matrix
open scoped MatrixOrder
open PshLines (realHessian_eq_fderiv)

variable {U M : Herm n} {a : ℝ}

theorem det_to_mixed (hn : 0 < n) (hu : U.PosSemidef) (ha : 0 ≤ a)
    (hdet : a^n ≤ U.det.re) (hm : M.PosDef) (hm1 : M.det = 1) :
    (n:ℝ) * a ≤ (M * U).trace.re := by
  let S := CFC.sqrt M
  have hp : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hsq : S * S = M := by
    rw [← sq]
    exact CFC.sq_sqrt M hm.posSemidef.nonneg
  let B := S * U * S
  have hb : B.PosSemidef := by
    simpa only [B, hp.isHermitian.eq] using hu.mul_mul_conjTranspose_same S
  have hd : B.det = U.det := by
    unfold B
    rw [Matrix.det_mul_comm,← Matrix.mul_assoc,hsq,Matrix.det_mul,hm1,one_mul]
  have ht : B.trace = (M * U).trace := by
    unfold B
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hsq]
  let b := hb.isHermitian.eigenvalues
  have hs : (∑ i, b i) = (M * U).trace.re := by
    rw [← ht,hb.isHermitian.trace_eq_sum_eigenvalues,← RCLike.ofReal_sum]
    rfl
  have hl : a^n ≤ ∏ i, b i := by
    rw [← hd,hb.isHermitian.det_eq_prod_eigenvalues,← RCLike.ofReal_prod] at hdet
    exact hdet
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1) b
    (fun _ _ => zero_le_one) (by simpa using hpos) (fun i _ => hb.eigenvalues_nonneg i)
  simp only [Real.rpow_one, Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,one_mul,hs] at h
  have hroot := Real.rpow_le_rpow (pow_nonneg ha n) hl (inv_pos.mpr hpos).le
  rw [Real.pow_rpow_inv_natCast ha hn.ne'] at hroot
  rw [mul_comm]
  exact (le_div_iff₀ hpos).mp (hroot.trans h)

abbrev Bilinear (n : ℕ) := ComplexModel n →L[ℝ] ComplexModel n →L[ℝ] ℝ

def complexPart (H : Bilinear n) : Herm n := fun j k =>
  ((H (coordinateVector j) (coordinateVector k) +
      H (Complex.I • coordinateVector j) (Complex.I • coordinateVector k) : ℝ) : ℂ) / 4 +
    Complex.I * ((H (coordinateVector j) (Complex.I • coordinateVector k) -
      H (Complex.I • coordinateVector j) (coordinateVector k) : ℝ) : ℂ) / 4

theorem complexPart_eq (u : ComplexModel n → ℝ) (x : ComplexModel n) :
    complexPart (fderiv ℝ (fderiv ℝ u) x) = complexHessian u x := by
  ext i j : 1
  simp only [complexPart,complexHessian,realHessian_eq_fderiv]

end InteriorCMA
