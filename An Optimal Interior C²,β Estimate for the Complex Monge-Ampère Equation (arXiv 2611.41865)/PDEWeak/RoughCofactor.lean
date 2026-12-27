import PDEWeak.RoughEllipticity
import PDEWeak.PullbackTests
import InteriorCMA.ClassicalMixed
import InteriorCMA.Cofactor

/-!
# The two lower bounds in the cofactor inequality

The determinant-one inverse is an admissible mixed test. Applied to the
averaged Hessian and to the identity, this same test also absorbs the
source by adding a quadratic at any centre.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open MeasureTheory Metric Filter Set Matrix
open scoped ContDiff Topology ComplexOrder Matrix.Norms.Elementwise MatrixOrder
open PshLines.FirstPass (ComplexModel)
open InteriorCMA InteriorCMA.Density
noncomputable section
namespace PDEWeak.Rough
variable {n : ℕ} {a b t m L : ℝ} {U H : Herm n}

def correction (n : ℕ) (L : ℝ) : ℝ := L / (8 * ((n:ℝ)+1))

theorem correction_nonneg (n : ℕ) (hL : 0 ≤ L) : 0 ≤ correction n L := by
  unfold correction
  positivity

private theorem mixed_adjugate_lower (hn : 0 < n) (hU : U.PosDef) (ha : 0 < a)
    (hd : U.det.re = a^n)
    (hmix : ∀ A : Herm n, A.PosDef → A.det = 1 → (n:ℝ)*b ≤ (A*H).trace.re) :
    (n:ℝ)*a^(n-1)*b ≤ (U.adjugate * H).trace.re := by
  have hd' : U.det = ((a^n : ℝ) : ℂ) := by
    rw [← hd, hU.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
    rfl
  let A : Herm n := (a:ℂ) • U⁻¹
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp hU.isUnit
  have hA : A.PosDef := hU.inv.smul (show (0:ℂ) < a by exact_mod_cast ha)
  have hdA : A.det = 1 := by
    apply mul_right_cancel₀ hunit.ne_zero
    unfold A
    rw [← det_mul, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hunit, det_smul,
      Fintype.card_fin, det_one, mul_one, one_mul, hd', Complex.ofReal_pow]
  have he : U.adjugate = a^(n-1) • A := by
    rw [KEBall.adjugate_eq_det_smul_inv hU, hd', Complex.ofReal_pow,
      show (a:ℂ)^n = (a:ℂ)^(n-1) * a by rw [← pow_succ, Nat.sub_add_cancel hn],
      ← Complex.ofReal_pow, mul_smul]
    rfl
  rw [he, Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (hmix A hA hdA) (pow_nonneg ha.le (n-1)))

/-- Both bounds for the linearization, with the adjugate convention for the
linearization. The last estimate is the arithmetic-geometric mean bound
on the trace of the same cofactor matrix. -/
theorem linearization_lower (hn : 0 < n) (ht : 0 < t)
    (hU : U.PosDef) (ha : 0 < a) (hd : U.det.re = a^n)
    (hb : a - correction n L * t^2 ≤ b)
    (hmix : ∀ A : Herm n, A.PosDef → A.det = 1 → (n:ℝ)*b ≤ (A*H).trace.re) :
    -((n:ℝ)*L/(8*((n:ℝ)+1))*a^(n-1)) ≤ (n:ℝ) * a^(n-1) * (b-a) / t^2 ∧
    (n:ℝ) * a^(n-1) * (b-a) / t^2 ≤
      (U.adjugate * ((t^2)⁻¹ • (H-U))).trace.re ∧
    (n:ℝ) * a^(n-1) ≤ U.adjugate.trace.re := by
  have hd' : (U.adjugate * U).trace.re = (n:ℝ)*a^n := by
    rw [Matrix.adjugate_mul, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
      Complex.mul_re, Complex.natCast_re, Complex.natCast_im, hd]
    ring
  have hm := mixed_adjugate_lower hn hU ha hd hmix
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ (sq_pos_of_pos ht)]
    unfold correction at hb
    linear_combination (n:ℝ)*a^(n-1) * hb
  · rw [Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul, ← div_eq_inv_mul,
      Matrix.mul_sub, trace_sub, Complex.sub_re, hd']
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    rw [show a^n = a^(n-1)*a by rw [← pow_succ, Nat.sub_add_cancel hn]]
    linarith only [hm]
  · have hi : ∀ A : Herm n, A.PosDef → A.det = 1 →
        (n:ℝ)*1 ≤ (A * 1).trace.re := fun A hA hdA =>
      det_to_mixed hn Matrix.PosSemidef.one zero_le_one (by simp) hA hdA
    simpa only [mul_one] using mixed_adjugate_lower hn hU ha hd hi

theorem corrected_nonnegative (hn : 0 < n) (ht : 0 < t) (hL : 0 ≤ L)
    (hU : U.PosDef) (ha : 0 < a) (hd : U.det.re = a^n)
    (hb : a - correction n L * t^2 ≤ b)
    (hmix : ∀ A : Herm n, A.PosDef → A.det = 1 → (n:ℝ)*b ≤ (A*H).trace.re) :
    0 ≤ (U.adjugate * ((t^2)⁻¹ • (H-U) + correction n L • (1:Herm n))).trace.re := by
  obtain ⟨h₁,h₂,h₃⟩ := linearization_lower hn ht hU ha hd hb hmix
  rw [Matrix.mul_add, trace_add, Complex.add_re]
  conv_rhs =>
    rhs
    rw [Matrix.mul_smul, Matrix.mul_one, trace_smul, Complex.smul_re, smul_eq_mul]
  have hc := mul_le_mul_of_nonneg_left h₃ (correction_nonneg n hL)
  unfold correction at *
  linear_combination h₁ + h₂ + hc

variable {o z : ComplexModel n} {u g : ComplexModel n → ℝ}

theorem inside_green (ht' : t ≤ 1/8) (hz : z ∈ closedBall o (3/2)) :
    closedBall z t ⊆ ball o 2 :=
  contained (by linarith [mem_closedBall.mp hz])

theorem green_two_large (hu : ContDiffOn ℝ 1 u (ball o 2))
    (ht : 0 < t) (ht' : t ≤ 1/8) (hz : z ∈ closedBall o (13/8)) :
    ContDiffAt ℝ 2 (green u t) z := by
  obtain ⟨v,hv,he⟩ := local_green_two hu ht
    (contained (by linarith [mem_closedBall.mp hz]))
  exact hv.contDiffAt.congr_of_eventuallyEq he

theorem green_two (hu : ContDiffOn ℝ 1 u (ball o 2))
    (ht : 0 < t) (ht' : t ≤ 1/8) (hz : z ∈ closedBall o (3/2)) :
    ContDiffAt ℝ 2 (green u t) z :=
  green_two_large hu ht ht' (closedBall_subset_closedBall (by norm_num) hz)

theorem green_source [NeZero n] (hm : 0 < m) (data : Data o g m L)
    (ht : 0 < t) (ht' : t ≤ 1/8) (hz : z ∈ closedBall o (3/2)) :
    representative o g L z - correction n L * t^2 ≤ green (representative o g L) t z := by
  have hd := (data.toRootMean hm.le (le_refl (∫ y in ball o 2, g y)) (1/4)).toBall (by norm_num) hm
  have hz' : z ∈ ball o (2-1/4) := closedBall_subset_ball (by norm_num) hz
  have ht'' : t ≤ (1/4)/2 := by linarith
  have hi := hd.radial t ht ht'' z hz'
  refine le_trans (le_of_eq ?_) (green_quadratic_lower ht hi
    (L := L/(4*((n:ℝ)+1))) ?_)
  · unfold correction
    field_simp
    ring
  intro s hs
  exact le_trans (le_of_eq (by ring))
    (hd.submean s hs.1 (hs.2.le.trans ht'') z hz').2

theorem pointwise [NeZero n] (hm : 0 < m) (data : Data o g m L)
    (mix : MixedEstimate o u (representative o g L))
    (ht : 0 < t) (ht' : t ≤ 1/8) (hz : z ∈ closedBall o (3/2))
    (hU : U.PosSemidef) (hd : U.det.re = (representative o g L z)^n) :
    0 ≤ (U.adjugate * ((t^2)⁻¹ • (averageHessian u t z - U) +
      correction n L • (1 : Herm n))).trace.re := by
  have ha := hm.trans_le (data.pointwise (closedBall_subset_ball (by norm_num) hz))
  exact corrected_nonnegative (NeZero.pos n) ht data.nonneg
    (positive_of_det hU (pow_pos ha n) hd.ge) ha hd (green_source hm data ht ht' hz)
    (mix t ht z (inside_green ht' hz))

end PDEWeak.Rough
