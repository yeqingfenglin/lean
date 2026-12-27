import PDEWeak.HarmonicDensity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Harmonic approximation of continuous boundary data

For a homogeneous harmonic function H of degree k > 0, the product
⟪v,x⟫ H(x) is a homogeneous harmonic function of degree k+1 plus
‖x‖² times a homogeneous harmonic function of degree k-1. Consequently
the restrictions of finite sums of homogeneous harmonic functions to
a sphere are invariant under multiplication by linear forms. We apply
Stone–Weierstrass to their multiplier algebra.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
open Laplacian Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PDEWeak
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace HarmonicPolynomials

private def D (v : E) (f : E → ℝ) (x : E) : ℝ := fderiv ℝ f x v

variable {f g : E → ℝ}

private lemma smooth_D (hf : ContDiff ℝ ∞ f) (v : E) : ContDiff ℝ ∞ (D v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma D_D (hf : ContDiff ℝ ∞ f) (u v x : E) :
    D u (D v f) x = fderiv ℝ (fderiv ℝ f) x u v := by
  have h := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hd : HasFDerivAt (D v f) ((fderiv ℝ (fderiv ℝ f) x).flip v) x := by
    simpa [D] using! h.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  unfold D
  rw [show fderiv ℝ (fun y => fderiv ℝ f y v) x = _ from hd.fderiv]
  rfl

private lemma D_comm (hf : ContDiff ℝ ∞ f) (u v : E) : D u (D v f) = D v (D u f) := by
  funext x
  rw [D_D hf, D_D hf]
  exact (contDiff_infty.mp hf 2).contDiffAt.isSymmSndFDerivAt (by simp) u v

private lemma D_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : E) :
    D v (f * g) = f * D v g + g * D v f := by
  funext x
  simp only [D, fderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    add_apply, smul_apply, smul_eq_mul,
    Pi.add_apply, Pi.mul_apply]

private lemma D_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : E) :
    D v (f + g) = D v f + D v g := by
  funext x
  simp only [D, fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    add_apply, Pi.add_apply]

private lemma D_D_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v x : E) :
    D v (D v (f * g)) x =
      f x * D v (D v g) x + g x * D v (D v f) x + 2 * (D v f x * D v g x) := by
  rw [D_mul hf hg, D_add (f := f * D v g) (g := g * D v f) (hf.mul (smooth_D hg v)) (hg.mul (smooth_D hf v)),
    D_mul hf (smooth_D hg v), D_mul hg (smooth_D hf v)]
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

variable [FiniteDimensional ℝ E]

private lemma lap_DD (hf : ContDiff ℝ ∞ f) :
    Δ f = ∑ i, D (stdOrthonormalBasis ℝ E i) (D (stdOrthonormalBasis ℝ E i) f) := by
  funext x
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, Finset.sum_apply]
  simp only [iteratedFDeriv_two_apply, D_D hf, Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma lap_D (hf : ContDiff ℝ ∞ f) (v : E) : Δ (D v f) = D v (Δ f) := by
  let b := stdOrthonormalBasis ℝ E
  rw [lap_DD (smooth_D hf v), lap_DD hf]
  funext x
  have he : D v (∑ i, D (b i) (D (b i) f)) x = ∑ i, D v (D (b i) (D (b i) f)) x := by
    change (fderiv ℝ (∑ i, D (b i) (D (b i) f)) x) v = ∑ i, (fderiv ℝ (D (b i) (D (b i) f)) x) v
    rw [fderiv_sum (fun i _ =>
      (smooth_D (smooth_D hf (b i)) (b i)).differentiable (by simp) x),
      sum_apply]
  rw [he, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D_comm hf _ v, D_comm (smooth_D hf _) _ v]

private lemma lap_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E) :
    Δ (f * g) x = f x * Δ g x + g x * Δ f x +
      2 * ∑ i, D (stdOrthonormalBasis ℝ E i) f x * D (stdOrthonormalBasis ℝ E i) g x := by
  rw [lap_DD (f := f*g) (hf.mul hg), lap_DD hf, lap_DD hg]
  simp only [Finset.sum_apply, D_D_mul hf hg, Finset.mul_sum, Finset.sum_add_distrib]

private def lin (v : E) : E → ℝ := innerSL ℝ v

private def rad (x : E) := ‖x‖ ^ 2

omit [FiniteDimensional ℝ E] in
private lemma smooth_lin (v : E) : ContDiff ℝ ∞ (lin v) := (innerSL ℝ v).contDiff

omit [FiniteDimensional ℝ E] in
private lemma smooth_rad : ContDiff ℝ ∞ (rad (E := E)) := contDiff_norm_sq ℝ

omit [FiniteDimensional ℝ E] in
private lemma D_lin (u v : E) : D u (lin v) = fun _ => ⟪u,v⟫ := by
  funext x
  rw [D, lin, ContinuousLinearMap.fderiv, innerSL_apply_apply, real_inner_comm]

omit [FiniteDimensional ℝ E] in
private lemma D_rad (u : E) : D u rad = (2 : ℝ) • lin u := by
  funext x
  unfold D rad
  rw [(hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv]
  simp [two_smul, lin, real_inner_comm u x, two_mul]

private lemma lap_lin (v : E) : Δ (lin v) = 0 := by
  rw [lap_DD (smooth_lin v)]
  simp only [D_lin]
  have h (c : ℝ) (u : E) : D u (fun _ => c) = 0 := by ext x; simp [D]
  simp [h]

private lemma lap_rad (x : E) : Δ (rad (E := E)) x = 2 * Module.finrank ℝ E := by
  rw [lap_DD smooth_rad, Finset.sum_apply]
  have h (u : E) : D u (D u rad) x = 2 * ⟪u,u⟫ := by
    rw [D_rad, D, fderiv_const_smul_field]
    rw [Pi.smul_apply, smul_apply, smul_eq_mul, lin, ContinuousLinearMap.fderiv]
    rfl
  simp [h, mul_comm]

private lemma lap_lin_mul (hf : ContDiff ℝ ∞ f) (hh : ∀ x, Δ f x = 0) (v x : E) :
    Δ (lin v * f) x = 2 * D v f x := by
  let b := stdOrthonormalBasis ℝ E
  have h := congrArg (fderiv ℝ f x) (b.sum_repr' v)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  rw [lap_mul (smooth_lin v) hf, lap_lin, hh]
  simp only [Pi.zero_apply, mul_zero, add_zero, zero_add, D_lin]
  exact congrArg (2 * ·) h

private lemma lap_rad_mul (hf : ContDiff ℝ ∞ f) (hh : ∀ x, Δ f x = 0) (x : E) :
    Δ (rad (E := E) * f) x = 2 * Module.finrank ℝ E * f x + 4 * D x f x := by
  let b := stdOrthonormalBasis ℝ E
  have h := congrArg (fderiv ℝ f x) (b.sum_repr' x)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  rw [lap_mul smooth_rad hf, lap_rad, hh]
  simp only [D_rad, Pi.smul_apply, lin, innerSL_apply_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]
  unfold D
  rw [h]
  ring

omit [FiniteDimensional ℝ E] in
private lemma euler (hf : ContDiff ℝ ∞ f) {k : ℕ}
    (hk : ∀ (c : ℝ) (x : E), f (c • x) = c^k * f x) (x : E) :
    D x f x = k * f x := by
  have h : HasDerivAt (fun t : ℝ => f (t • x)) (D x f x) 1 := by
    simpa [D, Function.comp_def] using!
      ((hf.differentiable (by simp) ((1 : ℝ) • x)).hasFDerivAt.comp_hasDerivAt (1 : ℝ)
        ((hasDerivAt_id' (1 : ℝ)).smul_const x))
  simp_rw [hk] at h
  simpa using h.unique ((hasDerivAt_pow k (1 : ℝ)).mul_const (f x))

omit [FiniteDimensional ℝ E] in
private lemma homog_D (hf : ContDiff ℝ ∞ f) {k : ℕ}
    (hk : ∀ (c : ℝ) (x : E), f (c • x) = c^(k+1) * f x) (v : E) :
    ∀ (c : ℝ) (x : E), D v f (c • x) = c^k * D v f x := by
  intro c x
  have he : (fun t : ℝ => D v f (t • x)) = (fun t : ℝ => t ^ k * D v f x) := by
    apply Continuous.ext_on (dense_compl_singleton (0 : ℝ))
      ((smooth_D hf v).continuous.comp (continuous_id.smul continuous_const))
      ((continuous_id.pow k).mul continuous_const)
    intro t ht
    have ht' : t ≠ 0 := ht
    have hfn : (fun y : E => f (t • y)) = (t^(k+1)) • f := funext (hk t)
    have hz := congrArg (fun g : E → ℝ => fderiv ℝ g x v) hfn
    simp only [fderiv_comp_smul, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
      smul_eq_mul] at hz
    apply mul_left_cancel₀ ht'
    change t * fderiv ℝ f (t • x) v = t * (t ^ k * fderiv ℝ f x v)
    rw [hz, pow_succ]
    ring
  exact congrFun he c

private lemma solid_scale {k : ℕ} (hf : ContDiff ℝ ∞ f)
    (hh : ∀ x, Δ f x = 0) (hk : ∀ (c : ℝ) (x : E), f (c • x) = c^k * f x)
    (a : ℝ) : Solid (a • f) := by
  refine ⟨contDiff_const.smul hf, ?_, k, ?_⟩
  · intro x
    rw [laplacian_smul a (contDiff_infty.mp hf 2).contDiffAt, hh, smul_zero]
  intro c x
  rw [Pi.smul_apply, Pi.smul_apply, hk, smul_eq_mul, smul_eq_mul]
  ring

private lemma solid_mul [Nontrivial E] (r : ℝ) (f : E → ℝ) (hf : Solid f) (v : E) :
    ∃ g h : E → ℝ, Solid g ∧ Solid h ∧
      ∀ x ∈ sphere (0:E) r, ⟪v,x⟫ * f x = g x + h x := by
  obtain ⟨hs, hh, k, hk⟩ := hf
  cases k with
  | zero =>
    have hc : f = fun _ => f 0 := by
      funext x
      simpa using (hk 0 x).symm
    have hv : D v f = 0 := by rw [hc]; ext; simp [D]
    refine ⟨lin v * f, fun _ => 0, ⟨(smooth_lin v).mul hs, ?_, 1, ?_⟩,
      ⟨contDiff_const, ?_, 0, ?_⟩, ?_⟩
    · intro x
      rw [lap_lin_mul hs hh, hv, Pi.zero_apply, mul_zero]
    · intro c x
      simp only [Pi.mul_apply, lin, map_smul, smul_eq_mul, hk, pow_zero, pow_one, one_mul]
      ring
    · intro x
      simp
    · intro c x
      simp
    intro x _
    simp [lin]
  | succ k =>
    let a : ℝ := ((Module.finrank ℝ E : ℝ) + 2 * k)⁻¹
    have hN : 0 < (Module.finrank ℝ E : ℝ) := by exact_mod_cast Module.finrank_pos
    have hden : (Module.finrank ℝ E : ℝ) + 2 * k ≠ 0 := by positivity
    have hd := smooth_D hs v
    have hdh (x : E) : Δ (D v f) x = 0 := by
      have hz : Δ f = fun _ => 0 := funext hh
      rw [lap_D hs, hz]
      simp [D]
    have hdk := homog_D hs hk v
    let q : E → ℝ := rad (E := E) * D v f
    let l : E → ℝ := lin v * f
    have hq : ContDiff ℝ ∞ q := smooth_rad.mul hd
    have hl : ContDiff ℝ ∞ l := (smooth_lin v).mul hs
    have haq : ContDiff ℝ ∞ (a • q) := contDiff_const.smul hq
    refine ⟨l - a • q, (r^2 * a) • D v f,
      ⟨hl.sub haq, ?_, k+2, ?_⟩, solid_scale hd hdh hdk _, ?_⟩
    · intro x
      rw [((contDiff_infty.mp hl 2).contDiffAt).laplacian_sub
        (contDiff_infty.mp haq 2).contDiffAt, laplacian_smul a
        (contDiff_infty.mp hq 2).contDiffAt, smul_eq_mul]
      unfold l q a
      rw [lap_lin_mul hs hh, lap_rad_mul hd hdh, euler hd hdk]
      field_simp
      ring
    · intro c x
      have hr : rad (c • x) = c^2 * rad x := by
        simp [rad, norm_smul, mul_pow]
      simp only [l, q, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
        hr, lin, map_smul, hk, hdk, pow_succ]
      ring
    intro x hx
    have hr : rad x = r^2 := by rw [rad, mem_sphere_zero_iff_norm.mp hx]
    simp only [l, q, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
      hr, lin, innerSL_apply_apply]
    ring

end HarmonicPolynomials

/-- Approximate arbitrary continuous boundary values on a sphere by
restrictions of globally harmonic functions. -/
theorem harmonic_approx_sphere [FiniteDimensional ℝ E] [Nontrivial E]
    (u : E → ℝ) (hu : Continuous u) {r ε : ℝ} (_hr : 0 < r) (hε : 0 < ε) :
    ∃ v : E → ℝ, ContDiff ℝ 2 v ∧ (∀ x, Δ v x = 0) ∧
      ∀ x ∈ sphere (0:E) r, |u x - v x| ≤ ε :=
  HarmonicPolynomials.approx_of_mul u hu hε (HarmonicPolynomials.solid_mul r)

end PDEWeak
