import PDEWeak.LLZEndpointDeterminant
import PDEWeak.LLZHarmonicTaylor
import KEBall.DirichletBoundaryHessianCluster
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Ellipticity of the frozen linearization

Rank-one quadratic tests recover the norm of the adjoint of each change
of variables. Compactness then bounds both the change and its inverse,
without any choice of a continuous family of changes of variables.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
open Metric Set InteriorCMA Laplacian InnerProductSpace
open scoped ComplexOrder MatrixOrder ContDiff RealInnerProductSpace
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
noncomputable section
namespace PDEWeak.Endpoint
open Campanato

section RealCoordinates

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def rank (z : E) : Hess E := (innerSL ℝ z).smulRight (innerSL ℝ z)

theorem rank_apply (z x y : E) : rank z x y = ⟪z,x⟫ * ⟪z,y⟫ := rfl

theorem rank_continuous : Continuous (@rank E _ _) := by
  change Continuous (fun z : E =>
    ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ) (innerSL ℝ z) (innerSL ℝ z))
  fun_prop

def square (z x : E) := (1/2:ℝ) * ⟪z,x⟫^2

theorem square_smooth (z : E) : ContDiff ℝ 2 (square z) := by
  exact contDiff_const.mul ((innerSL ℝ z).contDiff.pow 2)

theorem square_hess (z x : E) : fderiv ℝ (fderiv ℝ (square z)) x = rank z := by
  have he : square z = fun x => poly 0 0 (rank z) (x-0) := by
    ext x
    simp [square, poly, rank_apply, sq]
  rw [he, poly_hessian]
  intro a b
  rw [rank_apply,rank_apply,mul_comm]

variable [FiniteDimensional ℝ E]

theorem square_laplacian (z x : E) : Δ (square z) x = ‖z‖^2 := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    square_hess,rank_apply,← sq]
  exact (stdOrthonormalBasis ℝ E).sum_sq_inner_left z

open ContinuousLinearMap in
theorem inverse_adjoint (A : E ≃L[ℝ] E) (x : E) :
    (adjoint A.toContinuousLinearMap) ((adjoint A.symm.toContinuousLinearMap) x) = x := by
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left, adjoint_inner_left]
  simp

open ContinuousLinearMap in
theorem coordinate_norm_bounds (A : E ≃L[ℝ] E) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ z : E, ‖z‖ = 1 →
      ‖(adjoint A.toContinuousLinearMap) z‖ ≤ K ∧ (‖(adjoint A.toContinuousLinearMap) z‖)⁻¹ ≤ K) :
    ‖A.toContinuousLinearMap‖ ≤ K ∧ ‖A.symm.toContinuousLinearMap‖ ≤ K := by
  constructor
  · rw [← adjoint.norm_map A.toContinuousLinearMap]
    exact opNorm_le_of_unit_norm hK fun z hz => (h z hz).1
  rw [← adjoint.norm_map A.symm.toContinuousLinearMap]
  apply opNorm_le_of_unit_norm hK
  intro z hz
  let y := (adjoint A.symm.toContinuousLinearMap) z
  have he : (adjoint A.toContinuousLinearMap) y = z := inverse_adjoint A z
  have hy : y ≠ 0 := fun hy => by simp [← he,hy] at hz
  have hw : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)), inv_mul_cancel₀
      (norm_ne_zero_iff.mpr hy)]
  have hu := (h _ hw).2
  rwa [map_smul,he,norm_smul,hz,mul_one,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
    inv_inv] at hu

end RealCoordinates

variable {n : ℕ}

def Chart (H : Bilinear n) (A : ComplexModel n ≃L[ℝ] ComplexModel n) : Prop :=
  ∀ (v : ComplexModel n → ℝ) (p y : ComplexModel n), ContDiffAt ℝ 2 v (p + A y) →
    Δ (fun x => v (p + A x)) y = 4 * fderiv ℝ density H (fderiv ℝ (fderiv ℝ v) (p + A y))

theorem chart_exists {H : Bilinear n} (hp : (complexPart H).PosDef) :
    ∃ A, Chart H A := by
  obtain ⟨A,hA⟩ := mixed_coordinates _ (adjugate_pos hp)
  refine ⟨A,?_⟩
  intro v p y hv
  rw [hA v p y hv,density_deriv,complexPart_eq]

def weight (w : Bilinear n × ComplexModel n) :=
  Real.sqrt (4 * fderiv ℝ density w.1 (rank w.2))

theorem weight_continuous (n : ℕ) : Continuous (@weight n) := by
  have hc := (density_smooth n).continuous_fderiv (by norm_num)
  exact (continuous_const.mul ((hc.comp continuous_fst).clm_apply
    (rank_continuous.comp continuous_snd))).sqrt

open ContinuousLinearMap in
theorem Chart.weight_eq {H : Bilinear n} {A : ComplexModel n ≃L[ℝ] ComplexModel n}
    (hA : Chart H A) (z : ComplexModel n) :
    weight (H,z) = ‖(adjoint A.toContinuousLinearMap) z‖ := by
  have he : (fun x => square z (0 + A x)) = square ((adjoint A.toContinuousLinearMap) z) := by
    ext x
    simp [square, adjoint_inner_left]
  have ht := hA (square z) 0 0 (square_smooth z).contDiffAt
  rw [he, square_laplacian, square_hess] at ht
  unfold weight
  rw [← ht, Real.sqrt_sq (norm_nonneg _)]

theorem pos_of_lower {H : Bilinear n} {m : ℝ} (hm : 0 < m)
    (hp : (complexPart H).PosSemidef) (hd : m ≤ density H) : (complexPart H).PosDef := by
  refine hp.posDef_iff_det_ne_zero.mpr fun hz => ?_
  simp [density,hz] at hd
  exact hm.not_ge hd

open ContinuousLinearMap in
theorem uniform_chart (n : ℕ) (B : ℝ) {m : ℝ} (hm : 0 < m) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ H : Bilinear n, ‖H‖ ≤ B → (complexPart H).PosSemidef →
      m ≤ density H → ∃ A, Chart H A ∧ ‖A.toContinuousLinearMap‖ ≤ K ∧
        ‖A.symm.toContinuousLinearMap‖ ≤ K := by
  let _ : ProperSpace (Bilinear n) := FiniteDimensional.proper ℝ (Bilinear n)
  have hcl : IsClosed {H : Bilinear n | 0 ≤ complexPart H} := by
    apply isClosed_iff_forall_filter.mpr
    intro H F hF hmem hlim
    apply Matrix.nonneg_iff_posSemidef.mpr
    refine KEBall.dirichlet_posSemidef_of_tendsto_matrix
      (((continuous_complex_part n).tendsto H).mono_left hlim) ?_
    filter_upwards [Filter.le_principal_iff.mp hmem] with G hG
    exact Matrix.nonneg_iff_posSemidef.mp hG
  let S := {H : Bilinear n | 0 ≤ complexPart H} ∩
    {H : Bilinear n | m ≤ density H} ∩ closedBall (0 : Bilinear n) B
  let T := S ×ˢ sphere (0 : ComplexModel n) 1
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_left
    (hcl.inter
    (isClosed_le continuous_const (density_smooth n).continuous))
  have hT : IsCompact T := hS.prod (isCompact_sphere _ _)
  have hne : ∀ w ∈ T, weight w ≠ 0 := by
    rintro ⟨H,z⟩ ⟨⟨⟨hp,hd⟩,_⟩,hz⟩
    obtain ⟨A,hA⟩ := chart_exists (pos_of_lower hm (Matrix.nonneg_iff_posSemidef.mp hp) hd)
    rw [hA.weight_eq,norm_ne_zero_iff]
    intro he
    have he' := inverse_adjoint A.symm z
    change (adjoint A.symm.toContinuousLinearMap) ((adjoint A.toContinuousLinearMap) z) = z at he'
    rw [he,map_zero] at he'
    change z ∈ sphere (0 : ComplexModel n) 1 at hz
    simp [← he'] at hz
  have hc := (weight_continuous n).continuousOn (s := T)
  obtain ⟨C,hC⟩ := hT.exists_bound_of_continuousOn hc
  obtain ⟨D,hD⟩ := hT.exists_bound_of_continuousOn (hc.inv₀ hne)
  refine ⟨max 1 (max C D), le_max_left _ _, ?_⟩
  intro H hB hp hd
  obtain ⟨A,hA⟩ := chart_exists (pos_of_lower hm hp hd)
  refine ⟨A,hA,coordinate_norm_bounds A (zero_le_one.trans (le_max_left _ _)) ?_⟩
  intro z hz
  have hmem : (H,z) ∈ T :=
    ⟨⟨⟨hp.nonneg,hd⟩,mem_closedBall.mpr ((dist_zero_right H).le.trans hB)⟩,by simpa [mem_sphere] using hz⟩
  have h := hC _ hmem
  have h' := hD _ hmem
  change ‖(weight (H,z))⁻¹‖ ≤ D at h'
  rw [hA.weight_eq, Real.norm_of_nonneg (norm_nonneg _)] at h
  rw [hA.weight_eq, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] at h'
  exact ⟨h.trans ((le_max_left _ _).trans (le_max_right _ _)),
    h'.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end PDEWeak.Endpoint
