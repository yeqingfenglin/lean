import KahlerRigidity.MixedLimit
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

/-!
# Harmonicity in the real directions

The compression is skew-symmetric. Differentiating the compressed
Cauchy–Riemann equations and contracting a symmetric Hessian with this
skew-symmetric matrix gives zero trace. The same computation works on
the remaining real factor because the complex factor is invariant.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
open InnerProductSpace Set Filter Metric MvPolynomial
open scoped Laplacian ContDiff Topology InnerProductSpace

namespace KahlerRigidity.CheegerColding.MixedLimit

variable {k n a b : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin k)
local notation "H" => EuclideanSpace ℂ (Fin n)
local notation "Pₖ" => MvPolynomial (Fin k) ℂ
local notation "e" => EuclideanSpace.basisFun (Fin k) ℝ

local notation "V" => EuclideanSpace ℂ (Fin a)
local notation "R" => EuclideanSpace ℝ (Fin b)

private theorem rotation_skew (u v : H) :
    ⟪Complex.I • u, v⟫_ℝ = - ⟪u, Complex.I • v⟫_ℝ := by
  have he : ‖Complex.I • u + v‖ ^ 2 = ‖u - Complex.I • v‖ ^ 2 := by
    have h : Complex.I • (u - Complex.I • v) = Complex.I • u + v := by
      rw [smul_sub,smul_smul,Complex.I_mul_I,neg_one_smul,sub_neg_eq_add]
    rw [← h,norm_smul,Complex.norm_I,one_mul]
  rw [norm_add_sq_real,norm_sub_sq_real] at he
  simp only [norm_smul,Complex.norm_I,one_mul] at he
  linarith

theorem compression_inner (S : E →ₗᵢ[ℝ] H) (u v : E) :
    ⟪compression S u,v⟫_ℝ = ⟪Complex.I • S u,S v⟫_ℝ := by
  change ⟪∑ j, ⟪Complex.I • S u,S (e j)⟫_ℝ • e j,v⟫_ℝ = _
  conv_rhs => rw [← (e).sum_repr' v]
  simp only [sum_inner,real_inner_smul_left,map_sum,map_smul,inner_sum,
    real_inner_smul_right,mul_comm]

theorem harmonic_of_compression (S : E →ₗᵢ[ℝ] H) {F : E → ℂ} (hF : ContDiff ℝ 2 F)
    (h : ∀ x v, fderiv ℝ F x (compression S v) = Complex.I * fderiv ℝ F x v) :
    HarmonicOnNhd F univ := by
  have hd : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hh (x u v : E) : fderiv ℝ (fderiv ℝ F) x u (compression S v) =
      Complex.I * fderiv ℝ (fderiv ℝ F) x u v := by
    have he : (fun y => fderiv ℝ F y (compression S v)) =
        (fun y => Complex.I * fderiv ℝ F y v) := funext fun y => h y v
    have hdv := (hd x).clm_apply (differentiableAt_const v)
    have hder := congrArg (fun f : E → ℂ => fderiv ℝ f x u) he
    change fderiv ℝ (fun y => fderiv ℝ F y (compression S v)) x u =
      fderiv ℝ (fun y => Complex.I * fderiv ℝ F y v) x u at hder
    rw [fderiv_clm_apply (hd x) (differentiableAt_const _),fderiv_const_mul hdv,
      fderiv_clm_apply (hd x) (differentiableAt_const _)] at hder
    simpa using hder
  have hl (x : E) : Δ F x = 0 := by
    let A (i j : Fin k) := ⟪Complex.I • S (e i), S (e j)⟫_ℝ
    let B (i j : Fin k) := fderiv ℝ (fderiv ℝ F) x (e i) (e j)
    have hA (i j) : A i j = - A j i := by
      unfold A
      rw [rotation_skew,real_inner_comm (Complex.I • S (e j))]
    have hB (i j) : B i j = B j i :=
      (hF.contDiffAt.isSymmSndFDerivAt (by simp)) _ _
    have hz : (∑ i, ∑ j, A i j • B i j) = 0 := by
      have hn : (∑ i, ∑ j, A i j • B i j) = -(∑ i, ∑ j, A i j • B i j) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [hA i j,hB i j,neg_smul]
      rw [eq_neg_iff_add_eq_zero,← two_mul] at hn
      exact (mul_eq_zero.mp hn).resolve_left two_ne_zero
    apply (mul_eq_zero.mp (show Complex.I * Δ F x = 0 from ?_)).resolve_left Complex.I_ne_zero
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis F e,Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) hz
    rw [iteratedFDeriv_two_apply]
    change Complex.I * fderiv ℝ (fderiv ℝ F) x (e i) (e i) = _
    rw [← hh]
    change fderiv ℝ (fderiv ℝ F) x (e i) (∑ j, A i j • e j) = _
    simp only [map_sum,map_smul,B]
  exact fun x _ => ⟨hF.contDiffAt,Eventually.of_forall hl⟩

/-- Isometric inclusion of the real factor. -/
def realAxis (a b : ℕ) : EuclideanSpace ℝ (Fin b) →ₗᵢ[ℝ] SplitSpace a b where
  toFun y := WithLp.toLp 2 (0,y)
  map_add' x y := by simp [← WithLp.toLp_add]
  map_smul' c x := by simp [← WithLp.toLp_smul]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),WithLp.prod_norm_sq_eq_of_L2]
    simp

private theorem orthogonal_axes (z : V) (y : R) :
    ⟪realAxis a b y,axis a b z⟫_ℝ = 0 := by
  change ⟪WithLp.toLp 2 ((0:V),y),WithLp.toLp 2 (z,(0:R))⟫_ℝ = 0
  simp

/-- The compression on the ambient plane restricts to the compression
on the remaining real directions. -/
theorem compression_real (S : E →ₗᵢ[ℝ] H) (T : SplitSpace a b ≃ₗᵢ[ℝ] E)
    (hT : ∀ v, S (T (axis a b (Complex.I • v))) = Complex.I • S (T (axis a b v)))
    (v : R) :
    compression S (T (realAxis a b v)) =
      T (realAxis a b (compression (S.comp (T.toLinearIsometry.comp (realAxis a b))) v)) := by
  let U := S.comp (T.toLinearIsometry.comp (realAxis a b))
  apply ext_inner_right ℝ
  intro x
  obtain ⟨w,rfl⟩ := T.surjective x
  have he : w = axis a b w.fst + realAxis a b w.snd := by
    change w = WithLp.toLp 2 (w.fst,(0:R)) + WithLp.toLp 2 ((0:V),w.snd)
    simp [← WithLp.toLp_add]
    rfl
  rw [he,map_add,inner_add_right,inner_add_right,compression_inner,compression_inner,
    rotation_skew,← hT,S.inner_map_map,T.inner_map_map,T.inner_map_map,T.inner_map_map,
    orthogonal_axes,orthogonal_axes,(realAxis a b).inner_map_map,compression_inner,
    neg_zero]
  rfl

def HarmonicSlices (T : SplitSpace a b ≃ₗᵢ[ℝ] E) (P : Pₖ) : Prop :=
  ∀ z : V, HarmonicOnNhd (fun y : R => realEval (T (WithLp.toLp 2 (z,y))) P) univ

theorem LocalCR.harmonic {S : E →ₗᵢ[ℝ] H} {P : Pₖ} (h : LocalCR S P)
    (T : SplitSpace a b ≃ₗᵢ[ℝ] E)
    (hT : ∀ v, S (T (axis a b (Complex.I • v))) = Complex.I • S (T (axis a b v))) :
    HarmonicSlices T P := by
  intro z
  let L := T.toLinearIsometry.comp (realAxis a b)
  let G := fun y : R => T (WithLp.toLp 2 (z,y))
  have hg : G = fun y => L y + T (axis a b z) := by
    funext y
    change T (WithLp.toLp 2 (z,y)) = T (WithLp.toLp 2 (0,y)) + T (WithLp.toLp 2 (z,0))
    rw [← map_add]
    simp [← WithLp.toLp_add]
  let F := fun v : E => realEval v P
  have hF : ContDiff ℝ 2 F := (analytic_realEval P).contDiff
  have hG : ContDiff ℝ 2 G := hg.symm ▸ L.toContinuousLinearMap.contDiff.add contDiff_const
  apply harmonic_of_compression (S.comp L) (hF.comp hG)
  intro x v
  have hd : HasFDerivAt G L.toContinuousLinearMap x := by
    rw [hg]
    exact L.toContinuousLinearMap.hasFDerivAt.add_const _
  rw [(((analytic_realEval P (G x) (mem_univ _)).differentiableAt.hasFDerivAt).comp x hd).fderiv]
  change fderiv ℝ F (G x) (L (compression (S.comp L) v)) =
    Complex.I * fderiv ℝ F (G x) (L v)
  have he : compression S (L v) = L (compression (S.comp L) v) := compression_real S T hT v
  rw [← he]
  exact h.global _ _

end KahlerRigidity.CheegerColding.MixedLimit
