import KahlerRigidity.VectorBochnerDrift

/-!
# Product rule for the second flux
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

theorem nabla_pair_derivative (hV : ContMDiff Iᵣ IT ∞ (T% V))
    {B E C : TM} (hB : SmoothField B x) (hE : SmoothField E x) (hC : SmoothField C x)
    (a : TX x) :
    mvfderiv Iᵣ (fun y => g.inner y (nabla K V y (B y) (E y)) (C y)) x a =
      secondForm K V x a (B x) (E x) (C x) +
      g.inner x (nabla K V x (D.connection B x a) (E x)) (C x) +
      g.inner x (nabla K V x (B x) (D.connection E x a)) (C x) +
      g.inner x (nabla K V x (B x) (E x)) (D.connection C x a) := by
  let F : Fin 3 → TM := ![B,E,C]
  have hF (i) : SmoothField (F i) x := by
    fin_cases i
    · exact hB
    · exact hE
    exact hC
  have h := D.covariantTensorDerivative_on_fields
    (D.covariantTensorDerivative_isSmooth (form_smooth K hV)) F x
      (fun i => (hF i).self_of_nhds.mdifferentiableAt (by simp)) a
  have he (y : X) : (fun i => F i y) = ![B y,E y,C y] := by
    funext i
    fin_cases i <;> rfl
  have he0 (z : TX x) : Function.update ![B x,E x,C x] (0 : Fin 3) z =
      ![z,E x,C x] := by funext i; fin_cases i <;> rfl
  have he1 (z : TX x) : Function.update ![B x,E x,C x] (1 : Fin 3) z =
      ![B x,z,C x] := by funext i; fin_cases i <;> rfl
  have he2 (z : TX x) : Function.update ![B x,E x,C x] (2 : Fin 3) z =
      ![B x,E x,z] := by funext i; fin_cases i <;> rfl
  simp_rw [he] at h
  rw [Fin.sum_univ_succ,Fin.sum_univ_two] at h
  change secondForm K V x a (B x) (E x) (C x) =
    mvfderiv Iᵣ (fun y => D.covariantTensorDerivative (form K V) y ![B y,E y,C y]) x a -
      (D.covariantTensorDerivative (form K V) x (Function.update ![B x,E x,C x] 0
        (D.connection B x a)) +
      (D.covariantTensorDerivative (form K V) x (Function.update ![B x,E x,C x] 1
        (D.connection E x a)) +
       D.covariantTensorDerivative (form K V) x (Function.update ![B x,E x,C x] 2
        (D.connection C x a)))) at h
  simp_rw [he0,he1,he2,← nabla_inner K hV] at h
  linarith only [h]

theorem driftTensor_derivative (hV : ContMDiff Iᵣ IT ∞ (T% V))
    (x : X) (a b c e : TX x) :
    D.covariantTensorDerivative (driftTensor K V) x ![a,b,c,e] =
      secondForm K V x a b e (dbar K V x c) +
      g.inner x (nabla K V x b e) (nabla K V x a c) := by
  let B := FiberBundle.extend H b
  let C := FiberBundle.extend H c
  let E := FiberBundle.extend H e
  unfold LeviCivitaData.covariantTensorDerivative
  rw [Fin.sum_univ_succ,Fin.sum_univ_two]
  change mvfderiv Iᵣ (fun y => g.inner y (nabla K V y (B y) (E y)) (dbar K V y (C y))) x a -
    (g.inner x (nabla K V x (D.connection B x a) e) (dbar K V x c) +
    (g.inner x (nabla K V x b e) (dbar K V x (D.connection C x a)) +
     g.inner x (nabla K V x b (D.connection E x a)) (dbar K V x c))) = _
  rw [nabla_pair_derivative K hV (extend_reg b) (extend_reg e)
    (dbar_reg K (Eventually.of_forall hV) (extend_reg c)),nabla_field K hV (extend_reg c)]
  simp only [B,C,E,FiberBundle.extend_apply_self,map_add]
  ring

theorem adjoint_driftFlux (θ : X → ℝ) (hV : ContMDiff Iᵣ IT ∞ (T% V)) (x : X) :
    let e := g.orthonormalBasis x
    UniformWeight.adjoint D θ (driftFlux K hV) x =
      -(∑ i, ∑ j, (secondForm K V x (e i) (e j) (e i) (dbar K V x (e j)) +
        g.inner x (nabla K V x (e j) (e i)) (nabla K V x (e i) (e j)))) +
      ∑ j, g.inner x (nabla K V x (e j) (D.gradient θ x)) (dbar K V x (e j)) := by
  intro e
  rw [UniformWeight.adjoint,UniformWeight.divergence_eq_sum,← D.inner_gradient,g.symm x,
    drift_inner]
  simp only [trace_derivative D (driftTensor_smooth K hV) (drift_smooth K hV)
    (drift_inner K hV),driftTensor_derivative K hV]
  rfl

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
