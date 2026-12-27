import PDEWeak.RoughHessianKernel
import InteriorCMA.RadialFlux
import Mathlib.Analysis.Matrix.Order

/-!
# The bounded trace of smooth approximants

Testing against the translated bump controls the Laplacian pointwise.
The positive semidefinite complex Hessians then have uniformly bounded
entries. No estimate of the full real Hessian is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Filter Metric Set MeasureTheory TopologicalSpace PshLines InteriorCMA
open scoped Topology ContDiff ComplexOrder Convolution ENNReal
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
noncomputable section
namespace PDEWeak.Rough
variable {n : ℕ} {o x : ComplexModel n} {u f : ComplexModel n → ℝ} {B : ℝ}
local notation "X" => ComplexModel n

open Laplacian Matrix InnerProductSpace
open scoped Matrix MatrixOrder

private theorem lap_approx (hu : Continuous u) (j : ℕ) :
    Δ (approx u j) x = ∫ y, u y * Δ (fun z => (bump n j).normed volume (z-x)) y := by
  let e := stdOrthonormalBasis ℝ X
  let φ := (bump n j).normed volume
  have hφ : ContDiff ℝ 2 φ := (bump n j).contDiff_normed
  have hs : HasCompactSupport φ := (bump n j).hasCompactSupport_normed
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  change (∑ i, realHessian (translationPairing volume u φ) x (e i) (e i)) =
    ∫ y, u y * ∑ i, realHessian (fun z => φ (z-x)) y (e i) (e i)
  simp_rw [realHessian_translationPairing hu.locallyIntegrable hs hφ,
    realHessian_comp_sub,Finset.mul_sum]
  exact (integral_finsetSum _ fun i _ =>
    integrable_translationPairing_realHessian hu.locallyIntegrable hs hφ x (e i) (e i)).symm

theorem trace_bound_radius {r R : ℝ} (hu : Continuous u) (hB : 0 < B) (hΔ : LaplacianDensity o R u B)
    (hi : r + 1/32 ≤ R) (j : ℕ) (hx : x ∈ ball o r) : (complexHessian (approx u j) x).trace.re ≤ B := by
  obtain ⟨w,_,hw,ht⟩ := hΔ
  let φ (y : X) := (bump n j).normed volume (y-x)
  have hs : Function.support φ ⊆ ball o R :=
    (subset_tsupport φ).trans (bump_support hi hx j)
  have hn (y : X) : 0 ≤ φ y := (bump n j).nonneg_normed _
  have hc : ContDiff ℝ 2 φ :=
    (bump n j).contDiff_normed.comp (contDiff_id.sub contDiff_const)
  have hi : Integrable φ volume := (bump n j).integrable_normed.comp_sub_right x
  have hl : Δ (approx u j) x ≤ B := by
    rw [lap_approx hu, ht φ hc hs]
    calc
      _ ≤ ∫ y in ball o R, φ y * B := by
        refine integral_mono_of_nonneg ?_ (hi.mul_const B).integrableOn ?_
        · filter_upwards [hw] with y hy using mul_nonneg (hn y) hy.1
        · filter_upwards [hw] with y hy using mul_le_mul_of_nonneg_left hy.2 (hn y)
      _ = B := by
        rw [integral_mul_const,setIntegral_eq_integral_of_forall_compl_eq_zero]
        · unfold φ
          rw [integral_sub_right_eq_self,(bump n j).integral_normed,one_mul]
        exact fun y hy => by_contra fun h => hy (hs h)
  have hs2 : ContDiff ℝ 2 (approx u j) :=
    (smooth hu j).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  rw [laplacian_trace hs2] at hl
  linarith only [hl,hB]

theorem trace_bound (hu : Continuous u) (hB : 0 < B) (hΔ : LaplacianDensity o (3/2) u B)
    (j : ℕ) (hx : x ∈ ball o (23/16)) : (complexHessian (approx u j) x).trace.re ≤ B :=
  trace_bound_radius hu hB hΔ (by norm_num) j hx

theorem entry_le_trace {A : Herm n} (ha : A.PosSemidef) (i j : Fin n) :
    ‖A i j‖ ≤ A.trace.re := by
  let S := CFC.sqrt A
  have hp : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hs : S*Sᴴ=A := by rw [hp.isHermitian.eq,← sq]; exact CFC.sq_sqrt A ha.nonneg
  have hdiag (l : Fin n) : (∑ k, ‖S l k‖^2) ≤ A.trace.re := by
    have hb (a : Fin n) : 0 ≤ (A a a).re := (Complex.nonneg_iff.mp ha.diag_nonneg).1
    have ht : (A l l).re ≤ A.trace.re := by
      rw [Matrix.trace,Complex.re_sum]
      exact Finset.single_le_sum (fun a _ => hb a) (Finset.mem_univ l)
    refine le_trans (le_of_eq ?_) ht
    rw [← hs,Matrix.mul_apply,Complex.re_sum]
    simp only [Matrix.conjTranspose_apply, Complex.star_def,Complex.mul_conj,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  calc
    _ = ‖∑ k, S i k * star (S j k)‖ := by rw [← hs,Matrix.mul_apply]; rfl
    _ ≤ ∑ k, ‖S i k * star (S j k)‖ := norm_sum_le _ _
    _ ≤ ∑ k, (‖S i k‖^2 + ‖S j k‖^2)/2 := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul,norm_star]
      nlinarith only [sq_nonneg (‖S i k‖-‖S j k‖)]
    _ ≤ _ := by rw [← Finset.sum_div,Finset.sum_add_distrib]; linarith only [hdiag i,hdiag j]

end PDEWeak.Rough
