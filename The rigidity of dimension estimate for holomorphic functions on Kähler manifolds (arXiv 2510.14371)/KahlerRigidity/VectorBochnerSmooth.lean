import KahlerRigidity.VectorBochnerRegularity

/-!
# Smoothness of the metric contractions

The formula for the trace uses any orthonormal frame at a point.
We differentiate the underlying covariant tensors instead of the
pointwise choice of these frames.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => EuclideanSpace ℝ (Fin m)
local notation "TX" => TangentSpace (𝓡 m)
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
local notation "IT" => ((𝓡 m).prod 𝓘(ℝ, H))

variable {V W A : (y : X) → TangentSpace (𝓡 m) y} {θ : X → ℝ} {x : X}

theorem smooth_of_inner (g : RiemannianMetric m X)
    (h : ∀ W : TM, ContMDiffAt Iᵣ IT ∞ (T% W) x →
      ContMDiffAt Iᵣ R ∞ (fun y => g.inner y (V y) (W y)) x) :
    ContMDiffAt Iᵣ IT ∞ (T% V) x := by
  apply g.contMDiffAt_of_metricDual
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_clm_of_apply
  intro v
  let E := TangentSpace (𝓡 m) (M := X)
  let e := trivializationAt H E x
  have hv : ContMDiffAt Iᵣ IT ∞ (fun y => Bundle.TotalSpace.mk' H y v) x := by
    rw [Bundle.contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_id,by simpa using contMDiffAt_const (c := v)⟩
  have hZ := (e.contMDiffAt_symmL (IB := Iᵣ) (n := ∞)
    (FiberBundle.mem_baseSet_trivializationAt H E x)).clm_bundle_apply hv
  change ContMDiffAt Iᵣ R ∞ (fun y => (ContinuousLinearMap.inCoordinates H E ℝ
    (fun _ : X => ℝ) x y x y (g.inner y (V y))) v) x
  have he : trivializationAt ℝ (fun _ : X => ℝ) x = Bundle.Trivial.trivialization X ℝ := rfl
  simpa only [ContinuousLinearMap.inCoordinates,ContinuousLinearMap.comp_apply,he,
    Bundle.Trivial.continuousLinearMapAt_trivialization,ContinuousLinearMap.id_apply]
    using h _ hZ

theorem nabla_inner (hV : ContMDiff Iᵣ IT ∞ (T% V)) (x : X) (a b c : TX x) :
    g.inner x (nabla K V x a b) c =
      D.covariantTensorDerivative (form K V) x ![a,b,c] := by
  let B := FiberBundle.extend H b
  let C := FiberBundle.extend H c
  have h := inner_derivative D (dbar_reg K (Eventually.of_forall hV) (extend_reg b))
    (extend_reg c) a
  simp only [LeviCivitaData.covariantTensorDerivative,Fin.sum_univ_two,Matrix.cons_val_zero]
  change _ = mvfderiv Iᵣ (fun y => g.inner y (dbar K V y (B y)) (C y)) x a -
    (g.inner x (dbar K V x (D.connection B x a)) c +
      g.inner x (dbar K V x b) (D.connection C x a))
  rw [h]
  simp only [B,C,nabla,FiberBundle.extend_apply_self,map_sub,sub_apply]
  ring

theorem trace_inner (hV : ContMDiff Iᵣ IT ∞ (T% V)) (x : X) (v : TX x) :
    g.inner x (∑ i, nabla K V x (g.orthonormalBasis x i) (g.orthonormalBasis x i)) v =
      g.tensorTrace (k := 1) (D.covariantTensorDerivative (form K V)) x ![v] := by
  rw [map_sum,sum_apply]
  exact Finset.sum_congr rfl fun i _ => nabla_inner K hV x _ _ _

theorem trace_smooth (hV : ContMDiff Iᵣ IT ∞ (T% V)) :
    ContMDiff Iᵣ IT ∞ (T% (fun x => ∑ i,
      nabla K V x (g.orthonormalBasis x i) (g.orthonormalBasis x i))) := by
  intro x
  apply smooth_of_inner g
  intro W hW
  simp_rw [trace_inner K hV]
  have h := (D.covariantTensorDerivative_isSmooth (form_smooth K hV)).tensorTrace
    (g := g) (k := 1)
  have he (y : X) : ![W y] = fun _ : Fin 1 => W y := by ext i; fin_cases i; rfl
  simp_rw [he]
  exact h.contMDiffAt_apply (X := fun _ => W) (fun _ => hW)

theorem weightedLaplacian_smooth (hθ : ContMDiff Iᵣ R ∞ θ)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) :
    ContMDiff Iᵣ IT ∞ (T% (weightedLaplacian K θ V)) :=
  fun x => (trace_smooth K hV x).neg_section.add_section
    (dbar_smoothAt K (hV x) (D.contMDiff_gradient hθ x))

def energyTensor (V W : TM) : CovariantTensorEvaluation m X 2 :=
  fun x v => g.inner x (dbar K V x (v 0)) (dbar K W x (v 1))

theorem energyTensor_smooth (hV : ContMDiff Iᵣ IT ∞ (T% V))
    (hW : ContMDiff Iᵣ IT ∞ (T% W)) :
    IsSmoothCovariantTensor (energyTensor K V W) := by
  constructor
  · intro x
    let A : MultilinearMap ℝ (fun _ : Fin 2 => TX x) ℝ :=
      { toFun := fun v => g.inner x (dbar K V x (v 0)) (dbar K W x (v 1))
        map_update_add' := by intro _ v i a b; fin_cases i <;> simp [map_add]
        map_update_smul' := by intro _ v i c a; fin_cases i <;> simp }
    exact ⟨A,fun _ => rfl⟩
  intro U hU B hB x hx
  have h (i : Fin 2) := (hB i x hx).contMDiffAt (hU.mem_nhds hx)
  have hi := ((g.contMDiff x).clm_bundle_apply (dbar_smoothAt K (hV x) (h 0))).clm_bundle_apply
    (dbar_smoothAt K (hW x) (h 1))
  exact (show ContMDiffAt Iᵣ R ∞
    (fun y => g.inner y (dbar K V y (B 0 y)) (dbar K W y (B 1 y))) x from by
      simpa using (Bundle.contMDiffAt_totalSpace.mp hi).2).contMDiffWithinAt

theorem energy_smooth (hV : ContMDiff Iᵣ IT ∞ (T% V))
    (hW : ContMDiff Iᵣ IT ∞ (T% W)) : ContMDiff Iᵣ R ∞ (energy K V W) := by
  have h := (energyTensor_smooth K hV hW).tensorTrace (g := g) (k := 0)
  exact contMDiffOn_univ.mp
    (h.2 Set.univ isOpen_univ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i))

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
