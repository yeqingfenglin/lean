import WeakBase
import PDEWeak.RealRepresentative
import PDEWeak.Profile
import PDEWeak.LowerTests
import PDEWeak.UpperTests
import PDEWeak.TouchPSD
import KEBall.DiscPolynomialPoisson

/-!
# Polynomial approximation of finite-energy solutions on the disc

The one-dimensional determinant is one quarter of the Laplacian.
Apply the two Bedford--Taylor contact inequalities to smooth functions
with strictly larger or smaller Laplacian. A quadratic correction then
controls the error of the polynomial Dirichlet solve in the uniform norm.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Filter MeasureTheory Metric Set
open scoped ComplexOrder ContDiff ENNReal Laplacian Topology
open KEBall KEBall.BedfordTaylor KEBall.BrezisMerle KEBall.DiscPolynomial
open KEBall.Cegrell KEBall.MoserTrudinger CriticalMT PDEWeak
open PshLines.FirstPass (ComplexModel)

noncomputable section
namespace PaperAudit
namespace Disc

private theorem smooth_two : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) :=
  ENat.natCast_le_of_coe_top_le_withTop le_rfl 2

-- The scalar Hessian calculation follows KEBall.MoserTrudingerDisc.
private theorem hessian_positive {p : E 1 → ℝ} {x : E 1}
    (hp : ContDiffAt ℝ ∞ p x) (hΔ : 0 < Δ p x) : (complexHessian p x).PosDef := by
  have hd := complexHessian_det_re_eq_laplacian_div_four hp
  rw [Matrix.det_fin_one] at hd
  have he : complexHessian p x = Matrix.diagonal (fun _ : Fin 1 => ((Δ p x / 4 : ℝ) : ℂ)) := by
    ext i j
    rw [Subsingleton.elim i (0 : Fin 1), Subsingleton.elim j (0 : Fin 1)]
    simp only [Matrix.diagonal_apply_eq]
    apply Complex.ext
    · exact hd
    · rw [complexHessian_real_entry hp, realHessian_symm hp (realDirection 0) (imagDirection 0),
        sub_self]
      norm_num [Complex.mul_re, Complex.mul_im, Complex.inv_im]
  rw [he]
  apply Matrix.PosDef.diagonal
  intro _
  exact_mod_cast (div_pos hΔ (by norm_num) : 0 < Δ p x / 4)

private theorem disc_test {w : ComplexModel 1 → ℝ} {μ : ℝ}
    (hw : Continuous w) (hμ : 0 < μ)
    (h : BTSolution (complexUnitBall 1) w (fun z => μ * Real.exp (-w z)))
    {x : E 1} (hx : x ∈ unitBall 1)
    {φ : E 1 → ℝ} (hφ : ContDiff ℝ ∞ φ) (he : φ x = w (complexCoordinates 1 x)) :
    ((∀ᶠ y in 𝓝 x, φ y ≤ w (complexCoordinates 1 y)) →
      Δ φ x ≤ 4 * μ * Real.exp (-w (complexCoordinates 1 x))) ∧
    ((∀ᶠ y in 𝓝 x, w (complexCoordinates 1 y) ≤ φ y) →
      4 * μ * Real.exp (-w (complexCoordinates 1 x)) ≤ Δ φ x) := by
  let e := complexCoordinates 1
  have hz : e x ∈ complexUnitBall 1 :=
    mem_ball_zero_iff.mpr ((e.norm_map x).trans_lt (mem_ball_zero_iff.mp hx))
  have hf : Continuous (fun z => μ * Real.exp (-w z)) := continuous_const.mul hw.neg.rexp
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [LinearIsometryEquiv.symm_apply_apply] using e.symm.continuous.tendsto (e x)
  have hc : ContDiff ℝ ∞ (φ ∘ e.symm) := hφ.comp e.symm.toContinuousLinearEquiv.contDiff
  have hc₂ := (hc.of_le smooth_two).contDiffAt (x := e x)
  have heq : (φ ∘ e.symm) (e x) = w (e x) := by
    rw [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]
    exact he
  constructor
  · intro hle
    by_contra! hbad
    have hp : (PshLines.FirstPass.MongeAmpere.complexHessian (φ ∘ e.symm) (e x)).PosDef := by
      rw [complexHessian_coordinates hφ.contDiffAt]
      exact hessian_positive hφ.contDiffAt ((by positivity : 0 <
        4 * μ * Real.exp (-w (complexCoordinates 1 x))).trans hbad)
    have hl : ∀ᶠ z in 𝓝 (e x), (φ ∘ e.symm) z ≤ w z := by
      filter_upwards [ht.eventually hle] with z hz'
      simpa only [e, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply] using hz'
    have hd := h.lower_det (by decide) hw.continuousOn hz
      hf.continuousAt.upperSemicontinuousAt hc₂ hp heq hl
    rw [complexHessian_coordinates hφ.contDiffAt,
      complexHessian_det_re_eq_laplacian_div_four hφ.contDiffAt] at hd
    dsimp only [e] at hd
    linarith
  · intro hle
    have hl : ∀ᶠ z in 𝓝 (e x), w z ≤ (φ ∘ e.symm) z := by
      filter_upwards [ht.eventually hle] with z hz'
      simpa only [e, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply] using hz'
    have hp := h.upper_psd hw.continuousOn hz hc heq hl
    have hd := h.upper_det (by decide) hw.continuousOn hz
      hf.continuousAt.lowerSemicontinuousAt hc₂ hp heq hl
    rw [complexHessian_coordinates hφ.contDiffAt,
      complexHessian_det_re_eq_laplacian_div_four hφ.contDiffAt] at hd
    dsimp only [e] at hd
    linarith

private theorem interior_contact {u v : E 1 → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hz : ∀ x ∈ unitSphere 1, u x = v x) {z : E 1} (hZ : z ∈ closedUnitBall 1)
    (hlt : v z < u z) :
    ∃ x ∈ unitBall 1, ∀ᶠ y in 𝓝 x, u y - v y ≤ u x - v x := by
  obtain ⟨x, hx, hm⟩ := (isCompact_closedBall (0 : E 1) 1).exists_isMaxOn ⟨z, hZ⟩
    (hu.sub hv).continuousOn
  have hi : x ∈ unitBall 1 := by
    rw [unitBall, ← closedBall_sdiff_sphere]
    refine ⟨hx, fun hs => ?_⟩
    have hpos : 0 < u x - v x := (sub_pos.mpr hlt).trans_le (hm hZ)
    rw [hz x hs, sub_self] at hpos
    exact lt_irrefl _ hpos
  refine ⟨x, hi, ?_⟩
  filter_upwards [isOpen_ball.mem_nhds hi] with y hy
  exact hm (ball_subset_closedBall hy)

private theorem poisson_shift {p : E 1 → ℝ} (hp : ContDiff ℝ ∞ p)
    (a c : ℝ) (x : E 1) :
    Δ (p + a • (fun y : E 1 => ‖y‖ ^ 2 - (1 : ℝ)) + (fun _ : E 1 => c)) x =
      Δ p x + a * 4 := by
  have hq : ContDiff ℝ 2 (fun y : E 1 => ‖y‖ ^ 2 - 1) :=
    (contDiff_norm_sq ℝ).sub contDiff_const
  have hp₂ := hp.of_le smooth_two
  have ht : ContDiff ℝ 2 (a • (fun y : E 1 => ‖y‖ ^ 2 - (1 : ℝ))) := hq.const_smul a
  have hs : ContDiff ℝ 2 (p + a • (fun y : E 1 => ‖y‖ ^ 2 - (1 : ℝ))) :=
    hp₂.add ht
  rw [hs.contDiffAt.laplacian_add contDiffAt_const,
    InnerProductSpace.laplacian_const, Pi.zero_apply, add_zero,
    hp₂.contDiffAt.laplacian_add ht.contDiffAt,
    InnerProductSpace.laplacian_smul a hq.contDiffAt, smul_eq_mul, laplacian_disc_quadratic]

private theorem approximate {w : ComplexModel 1 → ℝ} {μ : ℝ}
    (hw : Continuous w) (hμ : 0 < μ)
    (h : BTSolution (complexUnitBall 1) w (fun z => μ * Real.exp (-w z)))
    (hz : ∀ x ∈ unitSphere 1, w (complexCoordinates 1 x) = 0) :
    ApproxEquation μ (w ∘ complexCoordinates 1) := by
  let v := w ∘ complexCoordinates 1
  have hv : Continuous v := hw.comp (complexCoordinates 1).continuous
  refine ⟨hμ, hv, hz, ?_⟩
  intro ε hε
  let f := fun x => 4 * μ * Real.exp (-v x)
  have hf : Continuous f := continuous_const.mul hv.neg.rexp
  obtain ⟨r, hr⟩ := exists_polynomial_uniformApprox hf.continuousOn hε
  obtain ⟨s, hs, hΔ⟩ := exists_polynomial_zeroDirichlet r
  let p := evaluate s
  have hp : ContDiff ℝ ∞ p := contDiff_evaluate s
  have hd (x : E 1) (hx : x ∈ unitBall 1) : |Δ p x - f x| ≤ ε := by
    rw [show Δ p x = evaluate r x from hΔ x]
    exact (hr x (ball_subset_closedBall hx)).le
  refine ⟨p, hp, ?_, hd⟩
  let q := fun y : E 1 => ‖y‖ ^ 2 - 1
  have hq : ContDiff ℝ ∞ q := (contDiff_norm_sq ℝ).sub contDiff_const
  have hb (a : ℝ) (x : E 1) (hx : x ∈ unitSphere 1) : (p + a • q) x = v x := by
    simp [p, hs x hx, q, mem_sphere_zero_iff_norm.mp hx, v, hz x hx]
  intro z hZ
  have hqz : -1 ≤ q z := by unfold q; linarith [sq_nonneg ‖z‖]
  have heq := mul_le_mul_of_nonneg_left hqz hε.le
  apply abs_le.mpr
  constructor
  · by_contra! hbad
    simp only [Function.comp_apply] at hbad
    have hlt : (p + (-ε) • q) z < v z := by
      change p z + (-ε) * q z < w (complexCoordinates 1 z)
      linarith
    obtain ⟨x,hx,hm⟩ := interior_contact hv (hp.add (hq.const_smul (-ε))).continuous
      (fun y hy => (hb (-ε) y hy).symm) hZ hlt
    let c := v x - (p + (-ε) • q) x
    let φ := p + (-ε) • q + (fun _ => c)
    have hφ : ContDiff ℝ ∞ φ := (hp.add (hq.const_smul (-ε))).add contDiff_const
    have he : φ x = v x := add_sub_cancel _ _
    have hl : ∀ᶠ y in 𝓝 x, v y ≤ φ y := by
      filter_upwards [hm] with y hy
      exact sub_le_iff_le_add'.mp hy
    have ht : f x ≤ Δ φ x := (disc_test hw hμ h hx hφ he).2 hl
    rw [show Δ φ x = Δ p x + (-ε) * 4 from poisson_shift hp (-ε) c x] at ht
    linarith [(abs_le.mp (hd x hx)).2]
  · by_contra! hbad
    simp only [Function.comp_apply] at hbad
    have hlt : v z < (p + ε • q) z := by
      change w (complexCoordinates 1 z) < p z + ε * q z
      linarith
    obtain ⟨x,hx,hm⟩ := interior_contact (hp.add (hq.const_smul ε)).continuous hv
      (hb ε) hZ hlt
    let c := v x - (p + ε • q) x
    let φ := p + ε • q + (fun _ => c)
    have hφ : ContDiff ℝ ∞ φ := (hp.add (hq.const_smul ε)).add contDiff_const
    have he : φ x = v x := add_sub_cancel _ _
    have hl : ∀ᶠ y in 𝓝 x, φ y ≤ v y := by
      filter_upwards [hm] with y hy
      change (p + ε • q) y + (v x - (p + ε • q) x) ≤ v y
      simp only [Pi.add_apply, Pi.smul_apply]
      linarith
    have ht : Δ φ x ≤ f x := (disc_test hw hμ h hx hφ he).1 hl
    rw [show Δ φ x = Δ p x + ε * 4 from poisson_shift hp ε c x] at ht
    linarith [(abs_le.mp (hd x hx)).1]

end Disc

private theorem disc_partition {w u : ComplexModel 1 → ℝ}
    (hw : Continuous w) (he : EqOn w u (complexUnitBall 1)) :
    MeanField.Z (w ∘ complexCoordinates 1) =
      ((Nat.factorial 1 : ℝ) / Real.pi^1) * Weak.Z (fun z => (u z : EReal)) := by
  let v := w ∘ complexCoordinates 1
  have hv : Continuous v := hw.comp (complexCoordinates 1).continuous
  have hve : Continuous (fun x => Real.exp (-v x)) := hv.neg.rexp
  have hi : IntegrableOn (fun x => Real.exp (-v x)) (unitBall 1) (volume0 1) :=
    hve.continuousOn.integrableOn_of_subset_isCompact (isCompact_closedBall _ _)
      measurableSet_ball ball_subset_closedBall (by
        rw [volume0_unitBall 1 (by decide)]
        exact ENNReal.one_ne_top)
  have hmean : meanExp (fun z => (u z : EReal)) = ENNReal.ofReal (MeanField.Z v) := by
    rw [meanExp_eq, exponentialIntegral, MeanField.Z,
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet :
      MeasurableSet (unitBall 1))] with x hx
    have hz : complexCoordinates 1 x ∈ complexUnitBall 1 :=
      mem_ball_zero_iff.mpr (((complexCoordinates 1).norm_map x).trans_lt (mem_ball_zero_iff.mp hx))
    simp only [v, Function.comp_apply, finiteEnergyWeight, if_pos hx, ENNReal.rpow_one,
      expNeg_coe, he hz]
  have hp : 0 ≤ MeanField.Z v := integral_nonneg fun _ => (Real.exp_pos _).le
  have ht := congrArg ENNReal.toReal hmean.symm
  rw [meanExp, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal (by positivity)] at ht
  exact ht

/-- Every normalized finite-energy solution on the disc has a continuous
real representative, with its values and the prescribed Laplacian
uniformly approximated by a single sequence of smooth functions. -/
theorem disc_approx {Λ : ℝ} {u : ComplexModel 1 → EReal}
    (hu : CriticalMT.Weak.Solution Λ u) :
    ∃ v : E 1 → ℝ, Disc.ApproxEquation (Λ / (2 * Real.pi)^1 / MeanField.Z v) v ∧
      EqOn u (realModelPotential v) (complexUnitBall 1) := by
  let w := Weak.extension u
  have hw : Continuous w := hu.continuous (by decide)
  have he : EqOn w (fun z => (u z).toReal) (complexUnitBall 1) := by
    intro z hz
    exact indicator_of_mem hz _
  have hz (x : E 1) (hx : x ∈ unitSphere 1) : w (complexCoordinates 1 x) = 0 := by
    have ho : complexCoordinates 1 x ∉ complexUnitBall 1 := by
      intro h
      have hlt := mem_ball_zero_iff.mp h
      rw [(complexCoordinates 1).norm_map, mem_sphere_zero_iff_norm.mp hx] at hlt
      exact lt_irrefl _ hlt
    exact indicator_of_notMem ho _
  have h := real_representative (by decide) hu
  have hc : Λ / (2 * Real.pi)^1 / MeanField.Z (w ∘ complexCoordinates 1) =
      coefficient Λ (fun z => (u z).toReal) := by
    have hp := Weak.Z_pos (by decide) (h.toWeak (by decide)).mem
    rw [disc_partition hw he, coefficient, mul_pow]
    field_simp
  refine ⟨w ∘ complexCoordinates 1, ?_, ?_⟩
  · rw [hc]
    exact Disc.approximate hw (h.coefficient_pos (by decide))
      (h.toBT_of_eqOn (by decide) hw.continuousOn he) hz
  · intro z hz'
    simp only [realModelPotential, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
    exact (hu.agrees (by decide) z hz').symm

end PaperAudit

#print axioms PaperAudit.disc_approx
