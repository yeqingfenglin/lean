import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Quadratic tests for Euclidean comparison

A smooth test of strictly negative Laplacian can be replaced locally by
an upper test formed from finitely many one-dimensional quadratics.
Choose an eigenbasis of the Hessian and increase each quadratic
coefficient by the same small positive amount. The sum of the second
derivatives stays negative, and the increase dominates the Taylor error.
-/

noncomputable section

open Set Filter Laplacian
open scoped ENat ContDiff Topology RealInnerProductSpace

namespace KahlerRigidity.CheegerColding

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A strict one-sided estimate of the second-order remainder, uniform
over all directions. Apply the mean value theorem along each segment
after subtracting the quadratic term. -/
private theorem taylor_upper (h : E → ℝ) (hh : ContDiff ℝ ∞ h) (x : E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ Metric.closedBall x R, z ≠ x →
      h z - h x < fderiv ℝ h x (z-x) +
        fderiv ℝ (fderiv ℝ h) x (z-x) (z-x) / 2 + ε * ‖z-x‖ ^ 2 := by
  let D := fderiv ℝ h
  let B := fderiv ℝ D x
  have hd : HasFDerivAt D B x :=
    ((hh.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  obtain ⟨R,hR,hbound⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hasFDerivAt_iff_isLittleO_nhds_zero.mp hd).def hε)
  refine ⟨R,hR,?_⟩
  intro z hz hne
  let w := z - x
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hwr : ‖w‖ ≤ R := by simpa only [w, Metric.mem_closedBall, dist_eq_norm] using hz
  let g := fun t : ℝ => h (x + t • w) - t ^ 2 * (B w w / 2)
  let g' := fun t : ℝ => D (x + t • w) w - t * B w w
  have hg (t : ℝ) : HasDerivAt g (g' t) t := by
    have hline : HasDerivAt (fun s : ℝ => x + s • w) w t := by
      simpa using ((hasDerivAt_id' t).smul_const w).const_add x
    have hh' := ((hh.differentiable (by simp) (x + t • w)).hasFDerivAt).comp_hasDerivAt t hline
    have hq : HasDerivAt (fun s : ℝ => s ^ 2 * (B w w / 2)) (t * B w w) t := by
      have hs : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using! hasDerivAt_pow 2 t
      rw [show t * B w w = 2 * t * (B w w / 2) by ring]
      exact hs.mul_const _
    exact hh'.sub hq
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
    (continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt).continuousOn (fun s _ => hg s)
  have ht' : ‖t • w‖ < ‖w‖ := by
    rw [norm_smul,Real.norm_of_nonneg ht.1.le]
    exact mul_lt_of_lt_one_left hw ht.2
  have hb : ‖D (x + t • w) - D x - B (t • w)‖ ≤ ε * ‖t • w‖ :=
    hbound (show t • w ∈ Metric.closedBall (0 : E) R from
      mem_closedBall_zero_iff.mpr (ht'.le.trans hwr))
  have hr : (D (x + t • w) - D x - B (t • w)) w < ε * ‖w‖ ^ 2 := by
    rw [sq,← mul_assoc]
    exact lt_of_le_of_lt ((le_abs_self _).trans
      ((D (x + t • w) - D x - B (t • w)).le_opNorm w))
      (mul_lt_mul_of_pos_right (hb.trans_lt (mul_lt_mul_of_pos_left ht' hε)) hw)
  simp only [sub_apply, map_smul, smul_apply,
    smul_eq_mul] at hr
  have hxw : x + w = z := add_sub_cancel _ _
  simp only [g,g',zero_smul,one_smul,add_zero,hxw,zero_pow (by decide : 2 ≠ 0),
    one_pow,zero_mul,one_mul,sub_zero,div_one] at he
  change h z - h x < D x w + B w w / 2 + ε * ‖w‖ ^ 2
  linarith only [hr,he]

variable [FiniteDimensional ℝ E]

/-- The diagonal coefficients of the Hessian sum to the Laplacian. -/
private theorem diagonal_hessian (h : E → ℝ) (hh : ContDiff ℝ ∞ h) (x : E) :
    ∃ (v : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
      (a : Fin (Module.finrank ℝ E) → ℝ),
      (Δ h) x = ∑ i, a i ∧
      ∀ w : E, fderiv ℝ (fderiv ℝ h) x w w = ∑ i, a i * ⟪v i, w⟫ ^ 2 := by
  let B := fderiv ℝ (fderiv ℝ h) x
  let T : E →ₗ[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearEquiv.toLinearMap.comp B.toLinearMap
  have hT (u w : E) : ⟪T u, w⟫ = B u w := InnerProductSpace.toDual_symm_apply
  have hs : T.IsSymmetric := by
    intro u w
    rw [hT,real_inner_comm,hT]
    exact hh.contDiffAt.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)) u w
  let v := hs.eigenvectorBasis rfl
  let a := hs.eigenvalues rfl
  have he (i) : T (v i) = a i • v i := hs.apply_eigenvectorBasis rfl i
  refine ⟨v,a,?_,?_⟩
  · rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis h v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
    change B (v i) (v i) = a i
    rw [← hT,he,real_inner_smul_left,real_inner_self_eq_norm_sq,v.norm_eq_one,one_pow,mul_one]
  · intro w
    change B w w = _
    rw [← hT,← v.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs w,he,real_inner_smul_right,real_inner_comm w]
    ring

end Taylor

/-- A smooth Euclidean upper test of strictly negative Laplacian admits
a strict quadratic majorant of strictly negative trace. -/
theorem quadratic_majorant {k : ℕ} (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (hh : ContDiff ℝ ∞ h) (x : EuclideanSpace ℝ (Fin k)) (hneg : (Δ h) x < 0) :
    ∃ (m : ℕ) (v : Fin m → EuclideanSpace ℝ (Fin k)) (c b : Fin m → ℝ),
      (∀ i, ‖v i‖ = 1) ∧ (∑ i, 2*c i) < 0 ∧
      ∃ R : ℝ, 0 < R ∧ ∀ z ∈ Metric.closedBall x R, z ≠ x →
        h z - h x < ∑ i, (c i * ⟪v i, z-x⟫ ^ 2 + b i * ⟪v i, z-x⟫) := by
  obtain ⟨v,a,htrace,hdiag⟩ := diagonal_hessian h hh x
  let tr := fun ε : ℝ => ∑ i, 2 * (a i / 2 + ε)
  have ht : tr 0 < 0 := by
    rw [htrace] at hneg
    simpa only [tr,add_zero,mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hneg
  have hc : Continuous tr := by unfold tr; fun_prop
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), tr ε < 0 :=
    (hc.continuousAt.eventually_lt continuousAt_const ht).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,htr,hε⟩ := (hev.and eventually_mem_nhdsWithin).exists
  obtain ⟨R,hR,hu⟩ := taylor_upper h hh x (show 0 < ε from hε)
  let D := fderiv ℝ h x
  refine ⟨_,v,fun i => a i / 2 + ε,fun i => D (v i),v.norm_eq_one,htr,R,hR,?_⟩
  intro z hz hne
  refine (hu z hz hne).trans_eq ?_
  have hlin : D (z-x) = ∑ i, ⟪v i, z-x⟫ * D (v i) := by
    have hd := congrArg D (v.sum_repr' (z-x))
    simpa only [map_sum,map_smul,smul_eq_mul] using hd.symm
  change D (z-x) + _ + _ = _
  rw [hlin, hdiag, ← v.sum_sq_inner_right (z-x),Finset.sum_div,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end KahlerRigidity.CheegerColding
