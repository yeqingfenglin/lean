import InteriorCMA.Extremum
import InteriorCMA.Determinant
import KEBall.DirichletLogTraceInequality
import KEBall.BedfordTaylorSmoothMeasure
import KEBall.ComplexMaximum

/-!
# The linearized trace inequality in complex coordinates

The fixed-determinant equation gives a nonnegative linearized Laplacian
of the ordinary trace. The proof transfers the contracted log-determinant
identity from KE-ball and uses positivity of the remaining trace products.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
open Metric Set Filter Matrix InteriorCMA
open KEBall (complexCoordinates)
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
open scoped ComplexOrder ContDiff MatrixOrder Matrix Topology
noncomputable section
namespace PDEWeak.Trace
variable {n : ℕ}
local notation "X" => ComplexModel n

theorem product_nonneg {A B : Herm n} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (A*B).trace.re := by
  let S := CFC.sqrt A
  have hp : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hs : S*S=A := by rw [← sq]; exact CFC.sq_sqrt A ha.nonneg
  have hc := hb.mul_mul_conjTranspose_same S
  rw [hp.isHermitian.eq] at hc
  rw [← hs,← Matrix.trace_mul_cycle]
  exact (RCLike.nonneg_iff.mp hc.trace_nonneg).1

theorem product_floor {A B : Herm n} {κ : ℝ} (ha : A.PosSemidef)
    (hb : (B-κ • (1:Herm n)).PosSemidef) :
    κ*A.trace.re ≤ (A*B).trace.re := by
  have h := product_nonneg ha hb
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_sub,Matrix.trace_smul,
    Complex.sub_re,Complex.smul_re,smul_eq_mul,sub_nonneg] at h
  exact h

theorem trace_inv {A : Herm n} (ha : A.PosDef) {m d : ℝ} (hm : 0 < m)
    (hd : 1 ≤ d) (hdet : m ≤ A.det.re) (ht : A.trace.re ≤ d) :
    (A⁻¹).trace.re ≤ (n:ℝ)/m*d^n := by
  have hd' := one_pos.trans_le hd
  have hh := product_floor ha.inv.posSemidef (trace_floor ha.posSemidef hdet hd' ht)
  rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp ha.isUnit),
    Matrix.trace_one,Fintype.card_fin,Complex.natCast_re,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀ hm,mul_comm _ m]
  exact hh.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hd (Nat.sub_le n 1)) (Nat.cast_nonneg _))

theorem trace_of_inv {A : Herm n} (ha : A.PosDef) {M d : ℝ} (hM : 0 < M)
    (hd : 1 ≤ d) (hdet : A.det.re ≤ M) (ht : (A⁻¹).trace.re ≤ d) :
    A.trace.re ≤ (n:ℝ)*M*d^n := by
  have hinv : M⁻¹ ≤ (A⁻¹).det.re := by
    have h : A.det = (A.det.re : ℂ) := by
      rw [ha.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
      rfl
    rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv',h,← Complex.ofReal_inv,Complex.ofReal_re]
    exact (inv_le_inv₀ hM ((RCLike.pos_iff.mp ha.det_pos).1)).mpr hdet
  simpa only [Matrix.nonsing_inv_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).mp ha.isUnit),
    div_inv_eq_mul] using
    trace_inv ha.inv (inv_pos.mpr hM) hd hinv ht

def T (v : X → ℝ) (x : X) := (complexHessian v x).trace.re

private theorem coordinate_hess {v : X → ℝ} (hv : ContDiff ℝ ∞ v) (x : KEBall.E n) :
    complexHessian v (complexCoordinates n x) =
      KEBall.complexHessian (v ∘ complexCoordinates n) x := by
  have hs : ContDiff ℝ ∞ (v ∘ complexCoordinates n) :=
    hv.comp (complexCoordinates n).toContinuousLinearEquiv.contDiff
  have he : (v ∘ complexCoordinates n) ∘ (complexCoordinates n).symm = v := by
    ext z
    simp
  rw [← KEBall.BedfordTaylor.complexHessian_coordinates (hs.contDiffAt (x := x)),he]

theorem smooth_T {v : X → ℝ} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (T v) := by
  let e := complexCoordinates n
  have he : T v = (fun y => (KEBall.complexHessian (v ∘ e) y).trace.re) ∘ e.symm := by
    funext x
    rw [Function.comp_apply,← coordinate_hess hv]
    simp [T,e]
  rw [he]
  exact (KEBall.contDiff_complexHessian_trace_real
    (hv.comp e.toContinuousLinearEquiv.contDiff)).comp e.symm.toContinuousLinearEquiv.contDiff

theorem linear_trace {v : X → ℝ} {b : ℝ} (hv : ContDiff ℝ ∞ v)
    (he : ∀ x ∈ ball (0:X) (1/4), (complexHessian v x).PosDef ∧
      (complexHessian v x).det.re = b) {x : X} (hx : x ∈ ball (0:X) (1/4)) :
    0 ≤ ((complexHessian v x)⁻¹ * complexHessian (T v) x).trace.re := by
  let e := complexCoordinates n
  let w := v ∘ e
  let U := e ⁻¹' ball (0:X) (1/4)
  have hu : IsOpen U := isOpen_ball.preimage e.continuous
  have hw : ContDiff ℝ ∞ w := hv.comp e.toContinuousLinearEquiv.contDiff
  have hp (y : KEBall.E n) (hy : y ∈ U) : (KEBall.complexHessian w y).PosDef := by
    rw [← coordinate_hess hv]
    exact (he _ hy).1
  obtain ⟨y,rfl⟩ := e.surjective x
  have hy : y ∈ U := hx
  have hc : (fun z => Real.log (KEBall.complexHessian w z).det.re) =ᶠ[𝓝 y]
      (fun _ => Real.log b) := by
    filter_upwards [hu.mem_nhds hy] with z hz
    rw [← coordinate_hess hv,(he _ hz).2]
  have ht : T v ∘ e = (fun z => (KEBall.complexHessian w z).trace.re) := by
    funext z
    exact congrArg (fun A : Herm n => A.trace.re) (coordinate_hess hv z)
  rw [coordinate_hess hv,coordinate_hess (smooth_T hv),ht,
    ← KEBall.complexLaplacian_eq_trace,
    KEBall.complexLaplacian_trace_complexHessian_eq_logdet_trace_add hw hu hp hy,
    KEBall.complexHessian_congr_of_eventuallyEq hc,KEBall.complexHessian_const]
  simp only [Matrix.trace_zero,Complex.zero_re,zero_add]
  apply Finset.sum_nonneg
  intro i _
  have hA := (hp y hy).inv.posSemidef
  simp only [Matrix.mul_assoc]
  apply product_nonneg hA
  rw [← Matrix.mul_assoc]
  exact hA.mul_mul_conjTranspose_same _

end PDEWeak.Trace
