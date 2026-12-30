import KahlerRigidity.UniformWeightOperators
import PoincareLib.Geometry.Riemannian.Measure.Green.CompactSupport
import PoincareLib.Geometry.Riemannian.Tensor.MetricTrace
import KahlerRigidity.ContactFields

/-!
# Commuting the divergence with a directional derivative

The scalar divergence is the metric contraction of a smooth two tensor.
Differentiating this trace and applying the covariant commutator gives
the Ricci correction for an arbitrary smooth real vector field.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000

open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => (EuclideanSpace ℝ (Fin m))
set_option quotPrecheck false in
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
set_option quotPrecheck false in
local notation "IT" => ((𝓡 m).prod 𝓘(ℝ, H))


theorem trace_eq_sum (g : RiemannianMetric m X) (x : X)
    (L : TangentSpace Iᵣ x →ₗ[ℝ] TangentSpace Iᵣ x) :
    LinearMap.trace ℝ _ L =
      ∑ i, g.inner x (L (g.orthonormalBasis x i)) (g.orthonormalBasis x i) := by
  let _ : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) := ⟨g.toRiemannianMetric⟩
  rw [LinearMap.trace_eq_sum_inner _ (g.orthonormalBasis x)]
  exact Finset.sum_congr rfl fun _ _ => g.symm x _ _

theorem divergence_eq_sum (D : LeviCivitaData g) (V : TM) (x : X) :
    divergence D V x =
      ∑ i, g.inner x (D.connection V x (g.orthonormalBasis x i)) (g.orthonormalBasis x i) :=
  trace_eq_sum g x _

def deformation (D : LeviCivitaData g) (V : TM) : CovariantTensorEvaluation m X 2 :=
  fun x v => g.inner x (D.connection V x (v 0)) (v 1)

theorem deformation_smooth (D : LeviCivitaData g) {V : TM}
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) : IsSmoothCovariantTensor (deformation D V) := by
  constructor
  · intro x
    let A : MultilinearMap ℝ (fun _ : Fin 2 => TangentSpace Iᵣ x) ℝ :=
      { toFun := fun v => g.inner x (D.connection V x (v 0)) (v 1)
        map_update_add' := by intro _ v i a b; fin_cases i <;> simp [map_add]
        map_update_smul' := by intro _ v i c a; fin_cases i <;> simp }
    exact ⟨A,fun _ => rfl⟩
  · intro U hU W hW
    have hconnection := D.smooth.contMDiff.contMDiff
      (show ContMDiffOn Iᵣ IT (∞ + 1) (T% V) Set.univ from by simpa using hV.contMDiffOn)
    have hc := (contMDiffOn_univ.mp hconnection).contMDiffOn.clm_bundle_apply (hW 0)
    have hi := (g.contMDiff.contMDiffOn.clm_bundle_apply hc).clm_bundle_apply (hW 1)
    intro x hx
    have hscalar := (Bundle.contMDiffAt_totalSpace.mp
      ((hi x hx).contMDiffAt (hU.mem_nhds hx))).2
    simpa [deformation] using hscalar.contMDiffWithinAt

theorem divergence_smooth (D : LeviCivitaData g) {V : TM}
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) : ContMDiff Iᵣ R ∞ (divergence D V) := by
  have ht := (deformation_smooth D hV).tensorTrace (g := g) (k := 0)
  have h := ht.2 Set.univ isOpen_univ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  rw [show divergence D V = _ from funext (divergence_eq_sum D V)]
  simpa [contMDiffOn_univ,RiemannianMetric.tensorTrace,deformation] using h

theorem adjoint_smooth (D : LeviCivitaData g) {φ : X → ℝ} {V : TM}
    (hφ : ContMDiff Iᵣ R ∞ φ) (hV : ContMDiff Iᵣ IT ∞ (T% V)) :
    ContMDiff Iᵣ R ∞ (adjoint D φ V) := by
  have hw : ContMDiff Iᵣ R ∞ (fun y => mvfderiv Iᵣ φ y (V y)) :=
    fun x => LeviCivitaData.contMDiffAt_mvfderiv_apply (hφ x) (hV x)
  exact (divergence_smooth D hV).neg.add hw

private theorem smooth_extend {x : X} (v : TangentSpace Iᵣ x) :
    SmoothField (FiberBundle.extend H v) x := by
  obtain ⟨s,hs,h⟩ := FiberBundle.exists_contMDiffOn_extend Iᵣ H (k := ∞) v
  filter_upwards [eventually_eventually_nhds.mpr hs] with y hy
  exact h.contMDiffAt hy

private theorem deformation_derivative (D : LeviCivitaData g) {V : TM}
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (x : X) (v : TangentSpace Iᵣ x) :
    let U := FiberBundle.extend H v
    D.covariantTensorDerivative (deformation D V) x ![V x,v,v] =
      g.inner x (ddField D V U V x) v := by
  intro U
  have hu : SmoothField U x := smooth_extend v
  have hw : SmoothField V x := Eventually.of_forall hV
  have h := inner_derivative D (connection_reg D hu hw) hu (V x)
  simp only [LeviCivitaData.covariantDerivativeOnFields] at h
  simp only [LeviCivitaData.covariantTensorDerivative, Fin.sum_univ_two, Matrix.cons_val_zero]
  change mvfderiv Iᵣ (fun y => g.inner y (D.connection V y (U y)) (U y)) x (V x) -
    (g.inner x (D.connection V x (D.connection U x (V x))) v +
      g.inner x (D.connection V x v) (D.connection U x (V x))) = _
  rw [h]
  simp only [U,ddField,
    FiberBundle.extend_apply_self,map_sub,sub_apply]
  ring

theorem divergence_commute (D : LeviCivitaData g) {V : TM}
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (x : X) :
    divergence D (D.covariantDerivativeOnFields V V) x =
      mvfderiv Iᵣ (divergence D V) x (V x) +
      LinearMap.trace ℝ _ ((D.connection V x).toLinearMap * (D.connection V x).toLinearMap) +
      D.ricci x (V x) (V x) := by
  have hd := D.sum_covariantTensorDerivative_eq_mvfderiv_metricTrace
    (deformation_smooth D hV) x (V x)
  have he : (fun y => ∑ i, deformation D V y
      ![g.orthonormalBasis y i,g.orthonormalBasis y i]) = divergence D V :=
    funext fun y => (divergence_eq_sum D V y).symm
  rw [he] at hd
  rw [divergence_eq_sum,← hd,trace_eq_sum g x]
  unfold LeviCivitaData.ricci
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let v := g.orthonormalBasis x i
  let U := FiberBundle.extend H v
  have hw : SmoothField V x := Eventually.of_forall hV
  have h := ddField_comm D (smooth_extend v) hw hw
  rw [FiberBundle.extend_apply_self] at h
  rw [deformation_derivative D hV]
  have hcurv : D.curvatureTensor x (V x) v (V x) v =
      g.inner x (D.curvature x v (V x) (V x)) v := by
    rw [D.curvatureTensor_swap_first,D.curvatureTensor_swap_last,neg_neg]
    rfl
  have h' := congrArg (fun a => g.inner x a v) h
  simp only [map_sub,sub_apply,ddField,FiberBundle.extend_apply_self] at h'
  change g.inner x (D.connection (D.covariantDerivativeOnFields V V) x v) v =
    g.inner x (ddField D V U V x) v + g.inner x (D.connection V x (D.connection V x v)) v +
    D.curvatureTensor x (V x) v (V x) v
  rw [hcurv]
  simp only [U,ddField,map_sub,sub_apply]
  linarith only [h']

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
