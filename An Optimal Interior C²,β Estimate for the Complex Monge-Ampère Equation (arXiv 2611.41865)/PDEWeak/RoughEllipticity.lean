import KEBall.DirichletClosedBallEllipticity
import KEBall.DirichletBoundaryHessianCluster
import PDEWeak.RoughHarnackDef
import PDEWeak.RoughHessianTrace

/-!
# Uniform ellipticity in Section 4

The constants are chosen on a compact set of matrices, before the potential
or the density is fixed. The lower determinant bound is the only lower
bound needed besides semipositivity.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open MeasureTheory Metric Filter Set KEBall InnerProductSpace Matrix
open scoped ContDiff Gradient Topology ComplexOrder Matrix.Norms.Elementwise MatrixOrder
open scoped RealInnerProductSpace
open PshLines.FirstPass.MongeAmpere InteriorCMA
noncomputable section
namespace PDEWeak.Rough
variable {n : ℕ} {a B c K : ℝ}

theorem norm_of_trace {A : Herm n} (hA : A.PosSemidef) (h : A.trace.re ≤ B) :
    ‖A‖ ≤ B :=
  (Matrix.norm_le_iff ((Complex.nonneg_iff.mp hA.trace_nonneg).1.trans h)).mpr
    fun i j => (entry_le_trace hA i j).trans h

theorem closed_psd : IsClosed {A : Herm n | A.PosSemidef} := by
  apply IsSeqClosed.isClosed
  intro u x hu hx
  exact dirichlet_posSemidef_of_tendsto_matrix hx (Eventually.of_forall hu)

theorem positive_of_det {A : Herm n} (hA : A.PosSemidef) (ha : 0 < a)
    (hd : a ≤ A.det.re) : A.PosDef := by
  apply hA.posDef_iff_det_ne_zero.mpr
  intro hz
  rw [hz, Complex.zero_re] at hd
  exact ha.not_ge hd

/-- Uniform bounds for the real operator associated to the complex cofactor. -/
def Bounds (n : ℕ) (a B c K : ℝ) : Prop :=
  ∀ A : Herm n, A.PosSemidef → A.trace.re ≤ B → a ≤ A.det.re →
    ‖dirichletCofactorOfMatrix A‖ ≤ K ∧
    ∀ v : E n, c * ‖v‖^2 ≤ ⟪dirichletCofactorOfMatrix A v, v⟫

theorem exists_bounds (n : ℕ) (ha : 0 < a) (B : ℝ) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ Bounds n a B c K := by
  let S : Set (Herm n) := closedBall 0 B ∩ ({A | A.PosSemidef} ∩ {A | a ≤ A.det.re})
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right
    (closed_psd.inter (isClosed_le continuous_const
      (Complex.continuous_re.comp continuous_id.matrix_det)))
  let Q (p : Herm n × E n) := ⟪dirichletCofactorOfMatrix p.1 p.2, p.2⟫
  have hQ : Continuous Q :=
    ((continuous_dirichletCofactorOfMatrix.comp continuous_fst).clm_apply continuous_snd).inner
      continuous_snd
  have hpos (p : Herm n × E n) (hp : p ∈ S ×ˢ sphere (0 : E n) 1) : 0 < Q p := by
    apply dirichletCofactorOfMatrix_pos (positive_of_det hp.1.2.1 ha hp.1.2.2)
    exact norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hp.2]; norm_num)
  obtain ⟨c,hc,hmin⟩ := (hS.prod (isCompact_sphere _ _)).exists_forall_le'
    hQ.continuousOn hpos
  obtain ⟨K,hK⟩ := hS.exists_bound_of_continuousOn
    continuous_dirichletCofactorOfMatrix.continuousOn
  refine ⟨c, max K 0, hc, le_max_right _ _, ?_⟩
  intro A hA ht hd
  have hmem : A ∈ S := ⟨mem_closedBall_zero_iff.mpr (norm_of_trace hA ht), hA, hd⟩
  refine ⟨(hK A hmem).trans (le_max_left _ _), fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hv' := norm_ne_zero_iff.mpr hv
  let z := ‖v‖⁻¹ • v
  have hz : z ∈ sphere (0 : E n) 1 := by
    apply mem_sphere_zero_iff_norm.mpr
    simp only [z, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ hv']
  calc
    _ ≤ Q (A,z) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (hmin (A,z) ⟨hmem,hz⟩) (sq_nonneg _)
    _ = _ := by
      simp only [Q, z, map_smul, real_inner_smul_left, real_inner_smul_right]
      field_simp

theorem Bounds.elliptic (hb : Bounds n a B c K) {Ω : Set (E n)} {U : E n → Herm n}
    (hm : AEStronglyMeasurable U (volume.restrict Ω))
    (hp : ∀ᵐ x ∂volume.restrict Ω,
      (U x).PosSemidef ∧ (U x).trace.re ≤ B ∧ a ≤ (U x).det.re) :
    RoughHarnack.Elliptic Ω (fun x => dirichletCofactorOfMatrix (U x)) c K := by
  refine ⟨continuous_dirichletCofactorOfMatrix.comp_aestronglyMeasurable hm, ?_, ?_⟩
  · filter_upwards [hp] with x hx using (hb (U x) hx.1 hx.2.1 hx.2.2).1
  · filter_upwards [hp] with x hx using (hb (U x) hx.1 hx.2.1 hx.2.2).2

end PDEWeak.Rough
