import KahlerRigidity.VectorBochnerDerivative
import KahlerRigidity.VectorBochnerBilinear

/-!
# The second flux

The covector evaluated on v is the trace of the pairing
of (∇_a U)(v) with U(a), where U is the antiholomorphic differential.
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

def driftTensor (V : TM) : CovariantTensorEvaluation m X 3 :=
  fun x v => g.inner x (nabla K V x (v 0) (v 2)) (dbar K V x (v 1))

theorem driftTensor_smooth (hV : ContMDiff Iᵣ IT ∞ (T% V)) :
    IsSmoothCovariantTensor (driftTensor K V) := by
  constructor
  · intro x
    let d₀ : DecidableEq (Fin 3) := inferInstance
    let M : MultilinearMap ℝ (fun _ : Fin 3 => TX x) ℝ :=
      { toFun := fun v => g.inner x (nablaBilinear K hV x (v 0) (v 2)) (dbar K V x (v 1))
        map_update_add' := by
          intro d v i a b
          cases Subsingleton.elim d d₀
          fin_cases i <;> simp [map_add]
        map_update_smul' := by
          intro d v i c a
          cases Subsingleton.elim d d₀
          fin_cases i <;> simp }
    exact ⟨M,fun _ => rfl⟩
  intro U hU B hB x hx
  have h (i : Fin 3) := (hB i x hx).contMDiffAt (hU.mem_nhds hx)
  let Z : Fin 3 → TM := ![B 0,B 2,fun y => dbar K V y (B 1 y)]
  have hZ (i : Fin 3) : ContMDiffAt Iᵣ IT ∞ (T% (Z i)) x := by
    fin_cases i
    · exact h 0
    · exact h 2
    exact dbar_smoothAt K (hV x) (h 1)
  have he (y : X) : (fun i => Z i y) = ![B 0 y,B 2 y,dbar K V y (B 1 y)] := by
    funext i
    fin_cases i <;> rfl
  have h₁ := (D.covariantTensorDerivative_isSmooth (form_smooth K hV)).contMDiffAt_apply hZ
  simp_rw [he,← nabla_inner K hV] at h₁
  exact h₁.contMDiffWithinAt

def driftFlux (hV : ContMDiff Iᵣ IT ∞ (T% V)) (x : X) : TX x := by
  let _ : FiniteDimensional ℝ (TX x) := by unfold TangentSpace; infer_instance
  let S := g.tensorTrace (k := 1) (driftTensor K V)
  have hS : IsSmoothCovariantTensor S := (driftTensor_smooth K hV).tensorTrace
  let L := (MultilinearMap.ofSubsingleton ℝ (TX x) ℝ (0 : Fin 1)).symm (hS.1 x).choose
  exact (g.inner x).inverse L.toContinuousLinearMap

theorem drift_inner (hV : ContMDiff Iᵣ IT ∞ (T% V)) (x : X) (a : TX x) :
    g.inner x (driftFlux K hV x) a =
      g.tensorTrace (k := 1) (driftTensor K V) x ![a] := by
  let _ : FiniteDimensional ℝ (TX x) := by unfold TangentSpace; infer_instance
  let S := g.tensorTrace (k := 1) (driftTensor K V)
  have hS : IsSmoothCovariantTensor S := (driftTensor_smooth K hV).tensorTrace
  let L := (MultilinearMap.ofSubsingleton ℝ (TX x) ℝ (0 : Fin 1)).symm (hS.1 x).choose
  have h := congrArg (fun F : TX x →L[ℝ] ℝ => F a)
    ((g.inner_isInvertible x).self_apply_inverse L.toContinuousLinearMap)
  refine h.trans ?_
  change (hS.1 x).choose (fun _ => a) = S x ![a]
  rw [← (hS.1 x).choose_spec]
  congr 1
  funext i
  fin_cases i
  rfl

theorem drift_smooth (hV : ContMDiff Iᵣ IT ∞ (T% V)) :
    ContMDiff Iᵣ IT ∞ (T% (driftFlux K hV)) := by
  intro x
  apply smooth_of_inner g
  intro W hW
  simp_rw [drift_inner]
  have h := (driftTensor_smooth K hV).tensorTrace (g := g) (k := 1)
  have he (y : X) : ![W y] = fun _ : Fin 1 => W y := by ext i; fin_cases i; rfl
  simp_rw [he]
  exact h.contMDiffAt_apply (X := fun _ => W) (fun _ => hW)

theorem drift_support (hV : ContMDiff Iᵣ IT ∞ (T% V)) (hc : HasCompactSupport V) :
    HasCompactSupport (driftFlux K hV) := by
  refine HasCompactSupport.of_support_subset_isCompact hc.isCompact fun x hx => ?_
  by_contra hn
  apply hx
  apply (g.inner_isInvertible x).injective
  ext a
  rw [drift_inner]
  simp [RiemannianMetric.tensorTrace,driftTensor,dbar_zero K hV hn]

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
