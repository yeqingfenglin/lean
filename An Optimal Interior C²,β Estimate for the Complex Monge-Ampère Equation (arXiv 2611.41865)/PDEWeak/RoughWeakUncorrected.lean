import PDEWeak.RoughWeak

/-!
# The weak cofactor inequality with its original source

The trace bound controls the density root on the same ball. Before any
quadratic correction the normalized Green error satisfies a divergence
inequality with an explicit source independent of the averaging radius.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open MeasureTheory Metric Filter Set InnerProductSpace
open KEBall (E complexCoordinates dirichletCofactorOfMatrix)
open scoped ContDiff Gradient Topology ComplexOrder Matrix.Norms.Elementwise RealInnerProductSpace
open PshLines.FirstPass (ComplexModel)
open InteriorCMA InteriorCMA.Annuli InteriorCMA.Density
noncomputable section
namespace PDEWeak.Rough.MatrixApproximation
variable {n : ℕ} {o : ComplexModel n} {u f g : ComplexModel n → ℝ}
  {B t m L : ℝ} {U : ComplexModel n → Herm n}
local notation "e" => complexCoordinates n
local notation "Ω" => ball (LinearIsometryEquiv.symm (complexCoordinates n) o) (3/2)

/-- The arithmetic-geometric mean inequality with the identity as test matrix
controls the original density root and hence the source in the weak equation. -/
theorem source_bounds [NeZero n] (h : MatrixApproximation o u f B U)
    (hm : 0 < m) (data : Data o g m L)
    (he : ∀ᵐ z ∂volume.restrict (ball o 2), representative o g L z ^ n = f z) :
    ∀ᵐ z ∂volume.restrict (ball o (3/2)), m ≤ g z ∧ g z ≤ B / (n:ℝ) ∧
      0 ≤ (n:ℝ)*L/(8*((n:ℝ)+1)) * g z^(n-1) ∧
      (n:ℝ)*L/(8*((n:ℝ)+1)) * g z^(n-1) ≤
        (n:ℝ)*L/(8*((n:ℝ)+1)) * (B/(n:ℝ))^(n-1) := by
  have hi : ball o (3/2) ⊆ ball o 2 := ball_subset_ball (by norm_num)
  have hμ := Measure.restrict_mono (μ := volume) hi le_rfl
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hL := data.nonneg
  have hc : 0 ≤ (n:ℝ)*L/(8*((n:ℝ)+1)) := by positivity
  filter_upwards [h.values, ae_mono hμ he, ae_mono hμ data.ae_eq,
    ae_mono hμ data.floor] with z hz hd heq hmz
  have hg := hm.le.trans hmz
  rw [heq] at hd
  have htr := det_to_mixed (NeZero.pos n) hz.1 hg (hd.trans hz.2.2.1.symm).le
    (Matrix.PosDef.one : (1 : Herm n).PosDef) Matrix.det_one
  rw [one_mul] at htr
  have hub : g z ≤ B / (n:ℝ) := by
    rw [le_div_iff₀ hn, mul_comm]
    exact htr.trans hz.2.1
  exact ⟨hmz,hub,mul_nonneg hc (pow_nonneg hg _),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg hub _) hc⟩

/-- Both sides of the weak Green formula are integrable for each fixed
scale. The bounds used here need not be uniform in that scale. -/
theorem weak_error_integrable (h : MatrixApproximation o u f B U)
    (hc : Continuous u) (hu : ContDiffOn ℝ 1 u (ball o 2))
    (ht : 0 < t) (ht' : t ≤ 1/8)
    (hw : RoughPoisson.W2p o (13/8) (normalized u t) 2)
    {ψ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    IntegrableOn (fun x => ⟪coefficient U x (∇ (normalized u t ∘ e) x), ∇ ψ x⟫) Ω volume ∧
    IntegrableOn (fun x => ψ x * ((U (e x)).adjugate *
      ((t^2)⁻¹ • (averageHessian u t (e x) - U (e x)))).trace.re) Ω volume := by
  obtain ⟨hV,hb⟩ := h.normalized_hessian hc hu ht ht'
  have hv : Continuous (normalized u t) := ((continuous_green hc ht.le).sub hc).div_const _
  obtain ⟨hg,hH⟩ := sobolev_mollification hw hv hV hb (by norm_num : (0:ℝ) < 3/2)
    (by norm_num)
  have hd : Continuous (∇ ψ) :=
    (toDual ℝ (E n)).symm.continuous.comp (hψ.continuous_fderiv (by simp))
  have hl : Continuous (fun z : (Herm n × E n) × E n =>
      ⟪dirichletCofactorOfMatrix z.1.1 z.1.2, z.2⟫) :=
    ((KEBall.continuous_dirichletCofactorOfMatrix.comp continuous_fst.fst).clm_apply
      continuous_fst.snd).inner continuous_snd
  have hr : Continuous (fun z : ℝ × (Herm n × Herm n) =>
      z.1 * (z.2.1.adjugate * z.2.2).trace.re) :=
    continuous_fst.mul (Complex.continuous_re.comp
      ((continuous_snd.fst.matrix_adjugate.matrix_mul continuous_snd.snd).matrix_trace))
  have h₁ := ((h.second.coordinates.pair hg.gradient_coordinates).pair
    (.fixed hd.continuousOn)).map hl
  have h₂ := ((BoundedLimit.fixed hψ.continuous.continuousOn).pair
    (h.second.coordinates.pair hH.coordinates)).map hr
  exact ⟨memLp_one_iff_integrable.mp (h₁.memLp 1),memLp_one_iff_integrable.mp (h₂.memLp 1)⟩

/-- The uncorrected weak divergence inequality and the resulting uniform
upper bound on the source pairing, for the same nonnegative test function. -/
theorem uncorrected [NeZero n] (h : MatrixApproximation o u f B U)
    (hc : Continuous u) (hu : ContDiffOn ℝ 1 u (ball o 2)) (hm : 0 < m) (data : Data o g m L)
    (he : ∀ᵐ z ∂volume.restrict (ball o 2), representative o g L z ^ n = f z)
    (mix : MixedEstimate o u (representative o g L))
    (ht : 0 < t) (ht' : t ≤ 1/8)
    (hw : RoughPoisson.W2p o (13/8) (normalized u t) 2)
    {ψ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    (hi : tsupport ψ ⊆ Ω) (hnn : ∀ x, 0 ≤ ψ x) :
    (∫ x in Ω, ⟪coefficient U x (∇ (normalized u t ∘ e) x), ∇ ψ x⟫) ≤
      (n:ℝ)*L/(8*((n:ℝ)+1)) * (∫ x in Ω, ψ x * g (e x)^(n-1)) ∧
    (n:ℝ)*L/(8*((n:ℝ)+1)) * (∫ x in Ω, ψ x * g (e x)^(n-1)) ≤
      (n:ℝ)*L/(8*((n:ℝ)+1)) * (B/(n:ℝ))^(n-1) * (∫ x in Ω, ψ x) := by
  let C := (n:ℝ)*L/(8*((n:ℝ)+1))
  have heq := ae_coordinates (ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball (by norm_num : (3:ℝ)/2 ≤ 2)) data.ae_eq)
  have hp := ae_coordinates (h.source_bounds hm data he)
  have htop : IntegrableOn (fun x => C * (B/(n:ℝ))^(n-1) * ψ x) Ω volume :=
    ((hψ.continuous.integrable_of_hasCompactSupport hs).restrict).const_mul _
  have hbound : ∀ᵐ x ∂volume.restrict Ω,
      0 ≤ C * (ψ x * g (e x)^(n-1)) ∧
      C * (ψ x * g (e x)^(n-1)) ≤ C * (B/(n:ℝ))^(n-1) * ψ x := by
    filter_upwards [hp] with x hx
    rw [mul_left_comm C, mul_comm (C * _)]
    exact ⟨mul_nonneg (hnn x) hx.2.2.1,mul_le_mul_of_nonneg_left hx.2.2.2 (hnn x)⟩
  have hmid : IntegrableOn (fun x => C * (ψ x * g (e x)^(n-1))) Ω volume := by
    apply Integrable.mono' htop
    · have hg := data.measurable.comp (e).continuous.measurable
      have hm' : Measurable (fun x => C * (ψ x * representative o g L (e x)^(n-1))) :=
        measurable_const.mul (hψ.continuous.measurable.mul (hg.pow_const (n-1)))
      apply hm'.aestronglyMeasurable.congr
      filter_upwards [heq] with x hx
      rw [hx]
    filter_upwards [hbound] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  constructor
  · have hwk := h.weak_error hc hu ht ht' hw 0 0 hψ hs hi
    simp only [zero_mul, add_zero, zero_smul] at hwk
    rw [Function.comp_def, hwk, ← integral_neg, ← integral_const_mul]
    apply integral_mono_ae (h.weak_error_integrable hc hu ht ht' hw hψ).2.neg hmid
    filter_upwards [ae_coordinates (h.linearization hm data he mix), heq] with x hx he'
    have hl := (hx t ht ht').1.trans (hx t ht ht').2.1
    rw [he'] at hl
    rw [Pi.neg_apply, ← mul_neg, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (neg_le.mp hl) (hnn x)
  · rw [← integral_const_mul, ← integral_const_mul]
    exact integral_mono_ae hmid htop (hbound.mono fun _ hx => hx.2)

end PDEWeak.Rough.MatrixApproximation
