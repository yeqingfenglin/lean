import PshLines.FirstPass.MongeAmpere
import InteriorCMA.Contact
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Strict comparison implies the lower-test inequality

We follow the perturbation in the proof of (4.5), using the real second
Fréchet derivatives in PshLines for the complex Hessian.
The argument for openness in the Hermitian subspace is adapted from
KEBall.DirichletPositiveMatrix (Apache-2.0).
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff Matrix Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
namespace InteriorCMA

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

/-- Classical strict comparison on compact subballs. This is where the
Bedford–Taylor comparison theorem for the given solution is needed. -/
def StrictComparison (o : X) (u f : X → ℝ) : Prop :=
  ∀ (x : X) (r : ℝ), 0 < r → closedBall x r ⊆ ball o 1 →
  ∀ ψ : X → ℝ, (∀ z ∈ closedBall x r, ContDiffAt ℝ 2 ψ z ∧
    (complexHessian ψ z).PosDef ∧ f z < (complexHessian ψ z).det.re) →
  (∀ z ∈ sphere x r, ψ z ≤ u z) → ψ x ≤ u x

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

/-- Lower test consequence of strict comparison, as used below (4.5). -/
theorem StrictComparison.lower_test {o x : X} {u f ψ : X → ℝ}
    (hc : StrictComparison o u f) (hx : x ∈ ball o 1)
    (hf : UpperSemicontinuousAt f x) (hψ : ContDiffAt ℝ 2 ψ x)
    (hpos : (complexHessian ψ x).PosDef)
    (he : ψ x = u x) (hle : ∀ᶠ z in 𝓝 x, ψ z ≤ u z) :
    (complexHessian ψ x).det.re ≤ f x := by
  by_contra! hs
  obtain ⟨b,hb,hnear⟩ := strict_nearby hψ hpos hf hs
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hnear.and hle).and (isOpen_ball.eventually_mem hx))
  have hp := hc x r hr (fun _ hz => (hsub hz).2) (tilt ψ x b (-(b*r^2/2)))
    (by
      intro z hz
      obtain ⟨hd,hP,hs'⟩ := (hsub hz).1.1
      obtain ⟨hD,hH⟩ := tilt_hessian hd x b (-(b*r^2/2))
      rw [hH]
      exact ⟨hD,hP,hs'⟩)
    (by
      intro z hz
      have hl := (hsub (sphere_subset_closedBall hz)).1.2
      unfold tilt
      rw [mem_sphere.mp hz]
      linarith [show 0 < b*r^2 by positivity])
  simp only [tilt, dist_self, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, he] at hp
  linarith [show 0 < b*r^2 by positivity]

/-- Scaling a test by a positive real factor. -/
theorem StrictComparison.scaled_test {o x : X} {u f ψ : X → ℝ} {a : ℝ}
    (hc : StrictComparison o u f) (hx : x ∈ ball o 1)
    (hf : UpperSemicontinuousAt f x) (hψ : ContDiffAt ℝ 2 ψ x)
    (hpos : (complexHessian ψ x).PosDef) (ha : 0 < a)
    (he : ψ x = a*u x) (hle : ∀ᶠ z in 𝓝 x, ψ z ≤ a*u z) :
    (complexHessian ψ x).det.re ≤ a^n * f x := by
  have hd : ContDiffAt ℝ 2 (a⁻¹ • ψ) x := hψ.const_smul a⁻¹
  have hP : (complexHessian (a⁻¹ • ψ) x).PosDef := by
    rw [complexHessian_smul hψ]
    exact hpos.smul (show (0:ℂ) < ↑(a⁻¹) by exact_mod_cast (inv_pos.mpr ha))
  have hx' : (a⁻¹ • ψ) x = u x := by
    rw [Pi.smul_apply, smul_eq_mul, he, inv_mul_cancel_left₀ ha.ne']
  have hn := hc.lower_test hx hf hd hP hx' (by
    filter_upwards [hle] with z hz
    exact (inv_mul_le_iff₀ ha).mpr hz)
  rw [complexHessian_smul hψ, Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, inv_pow] at hn
  exact (inv_mul_le_iff₀ (pow_pos ha _)).mp hn

/-- Identification of the Hessian in (4.5) and the comparison used in
both contact arguments. -/
theorem StrictComparison.to_lower {o : X} {u f : X → ℝ} {G : ℝ → X → ℝ}
    (hc : StrictComparison o u f) (hf : ∀ x ∈ ball o 1, UpperSemicontinuousAt f x)
    (hG : ∀ s, 0 < s → s ≤ 1/2 → ∀ z ∈ ball o 1, ContDiffAt ℝ 2 (G s) z) :
    LowerComparison o u f G (fun s => complexHessian (G s)) := by
  intro p r _ hsub x hx t h A b c ht ht1 hh hh1 hA he hle hpos
  have hx' := hsub (ball_subset_closedBall hx)
  have hd₁ := hG t ht ht1 x hx'
  have hd₂ := hG h hh hh1 x hx'
  have hd₃ : ContDiffAt ℝ 2 (A • G h) x := hd₂.const_smul A
  have hd₄ : ContDiffAt ℝ 2 (G t + A • G h) x := hd₁.add hd₃
  obtain ⟨hd,hH⟩ := tilt_hessian hd₄ p b c
  rw [complexHessian_add hd₁ hd₃, complexHessian_smul hd₂] at hH
  change complexHessian (barrier G t h A b c p) x =
    complexHessian (G t) x + A • complexHessian (G h) x - b • (1 : Herm n) at hH
  rw [← hH] at hpos ⊢
  exact hc.scaled_test hx' (hf x hx') hd hpos (by positivity) he
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx)
      (fun z hz => hle z (ball_subset_closedBall hz)))

end InteriorCMA
