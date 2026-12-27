import PDEWeak.RoughMatrixEllipticity
import PDEWeak.RoughDifference
import PDEWeak.RoughHarnack
import PDEWeak.RoughMatrixLinearization

/-!
# From the cofactor inequality to weak Harnack

Use the same cofactor matrix for every scale t. Adding a quadratic
absorbs the lower bound for the source and produces a homogeneous weak
subsolution. Its cost on a ball of radius 2s is at most 4 S s².
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open MeasureTheory Metric Filter Set InnerProductSpace
open KEBall (E complexCoordinates dirichletCofactorOfMatrix)
open scoped ContDiff Gradient Topology ComplexOrder Matrix.Norms.Elementwise RealInnerProductSpace
open PshLines.FirstPass (ComplexModel)
open InteriorCMA InteriorCMA.Annuli InteriorCMA.Density
noncomputable section
namespace PDEWeak.Rough
variable {n : ℕ} {o : ComplexModel n} {u f g : ComplexModel n → ℝ}
  {c K B t m L : ℝ} {v : ℕ → ComplexModel n → ℝ} {U : ComplexModel n → Herm n}
local notation "X" => ComplexModel n
local notation "e" => complexCoordinates n
local notation "Ω" => ball (LinearIsometryEquiv.symm (complexCoordinates n) o) (3/2)

def coefficient (U : X → Herm n) (x : E n) :=
  dirichletCofactorOfMatrix (U (e x))

namespace Approximation

theorem symmetric (h : Approximation o u f B v U (3/2)) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ a b : E n,
      ⟪coefficient U x a, b⟫ = ⟪coefficient U x b, a⟫ := by
  filter_upwards [ae_coordinates h.values] with x hx
  exact KEBall.dirichletCofactorOfMatrix_symmetric hx.1.isHermitian

theorem divergence_free (h : Approximation o u f B v U (3/2)) (a : E n)
    {ψ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    (hi : tsupport ψ ⊆ Ω) : (∫ x in Ω, ⟪coefficient U x a, ∇ ψ x⟫) = 0 :=
  weak_piola_column h.strict_smooth h.strict_positive h.strict_limit a hψ hs hi

theorem elliptic [NeZero n] (h : Approximation o u f B v U (3/2))
    (hm : 0 < m) (data : Data o g m L)
    (he : ∀ᵐ z ∂volume.restrict (ball o 2), representative o g L z ^ n = f z)
    (hb : Bounds n (m^n) B c K) : RoughHarnack.Elliptic Ω (coefficient U) c K := by
  apply hb.elliptic h.second.coordinates.measurable
  apply ae_coordinates (P := fun z => (U z).PosSemidef ∧ (U z).trace.re ≤ B ∧ m^n ≤ (U z).det.re)
  have hi : ball o (3/2) ⊆ ball o 2 := ball_subset_ball (by norm_num)
  filter_upwards [h.values,ae_mono (Measure.restrict_mono hi le_rfl) he,
    ae_restrict_mem measurableSet_ball] with z hz hd hmem
  exact ⟨hz.1,hz.2.1,(pow_le_pow_left₀ hm.le (data.pointwise (hi hmem)) n).trans_eq
    (hd.trans hz.2.2.symm)⟩

end Approximation

/-- Green identity for the normalized error with an optional quadratic. -/
theorem MatrixApproximation.weak_error (h : MatrixApproximation o u f B U)
    (hc : Continuous u)
    (hu : ContDiffOn ℝ 1 u (ball o 2)) (ht : 0 < t) (ht' : t ≤ 1/8)
    (hw : RoughPoisson.W2p o (13/8) (normalized u t) 2)
    (S : ℝ) (p : E n) {ψ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hs : HasCompactSupport ψ) (hi : tsupport ψ ⊆ Ω) :
    (∫ x in Ω, ⟪coefficient U x
      (∇ (fun z => normalized u t (e z) + S * ‖z-p‖^2) x), ∇ ψ x⟫) =
      -∫ x in Ω, ψ x * ((U (e x)).adjugate *
        ((t^2)⁻¹ • (averageHessian u t (e x) - U (e x)) + S • (1 : Herm n))).trace.re := by
  have hv : Continuous (normalized u t) :=
    ((continuous_green hc ht.le).sub hc).div_const _
  obtain ⟨hV,hb⟩ := h.normalized_hessian hc hu ht ht'
  exact h.approximation.weak_sobolev hv hw hV hb S p hψ hs hi

theorem MatrixApproximation.corrected [NeZero n] (h : MatrixApproximation o u f B U)
    (hc : Continuous u) (hu : ContDiffOn ℝ 1 u (ball o 2)) (hm : 0 < m) (data : Data o g m L)
    (he : ∀ᵐ z ∂volume.restrict (ball o 2), representative o g L z ^ n = f z)
    (mix : MixedEstimate o u (representative o g L))
    (hb : Bounds n (m^n) B c K) (ht : 0 < t) (ht' : t ≤ 1/8)
    (hw : RoughPoisson.W2p o (13/8) (normalized u t) 2) :
    RoughHarnack.Corrected Ω (normalized u t ∘ e) (coefficient U) c K (correction n L) := by
  refine ⟨h.approximation.elliptic hm data he hb, ?_, ?_⟩
  · intro x hx
    have hz : e x ∈ ball o (3/2) := by
      change x ∈ e ⁻¹' ball o (3/2)
      rwa [LinearIsometryEquiv.preimage_ball]
    have hq := hw.regular.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hz))
    exact (hq.comp x (e).toContinuousLinearEquiv.contDiff.contDiffAt).contDiffWithinAt
  intro p ψ hψ hs hsub hnonneg
  simp only [Function.comp_apply]
  rw [h.weak_error hc hu ht ht' hw (correction n L) p hψ hs hsub,neg_nonpos]
  apply integral_nonneg_of_ae
  have hpoint := h.linearization hm data he mix
  filter_upwards [ae_coordinates hpoint] with x hx
  exact mul_nonneg (hnonneg x) (hx t ht ht').2.2

/-- The weak Harnack constant is chosen uniformly for the family of
solutions with the same trace bound and lower density data. -/
theorem harnack_of_matrix (o : X) (hn : 2 ≤ n) (hm : 0 < m) (hL : 0 ≤ L) {B : ℝ} (hB : 0 < B) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (u f g : X → ℝ) (U : X → Herm n),
      Continuous u → ContDiffOn ℝ 1 u (ball o 2) → Data o g m L →
      (∀ᵐ z ∂volume.restrict (ball o 2), representative o g L z ^ n = f z) →
      MixedEstimate o u (representative o g L) → MatrixApproximation o u f B U →
      (∀ t, 0 < t → t ≤ 1/8 → RoughPoisson.W2p o (13/8) (normalized u t) 2) →
      ∀ t, 0 < t → t ≤ 1/8 → ∀ x ∈ ball o 1, WeakHarnack (normalized u t) x H := by
  let _ : NeZero n := ⟨by omega⟩
  have hb := explicit_bounds (n := n) (pow_pos hm n) hB
  have hc : 0 < m^n / (4*B) := by positivity
  have hK : 0 ≤ B^(n-1)/4 := by positivity
  obtain ⟨H,hH,h⟩ := rough_harnack hn hc hK (correction_nonneg n hL)
  refine ⟨H,hH,?_⟩
  intro u f g U hc' hd data he mix hv hw t ht ht'
  exact h o (normalized u t) (coefficient U) (hv.corrected hc' hd hm data he mix hb ht ht'
    (hw t ht ht'))

end PDEWeak.Rough
