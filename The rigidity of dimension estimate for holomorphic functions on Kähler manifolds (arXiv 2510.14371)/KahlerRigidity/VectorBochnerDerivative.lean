import KahlerRigidity.VectorBochnerSmooth
import PoincareLib.Geometry.Riemannian.Tensor.Commutation.SecondDerivative

/-!
# Differentiating the weighted contraction of a vector-valued form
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

theorem nabla_field (hV : ContMDiff Iᵣ IT ∞ (T% V))
    (hA : SmoothField A x) (a : TX x) :
    D.connection (fun y => dbar K V y (A y)) x a =
      nabla K V x a (A x) + dbar K V x (D.connection A x a) := by
  apply (g.inner_isInvertible x).injective
  ext c
  rw [map_add,add_apply,nabla_inner K hV]
  let C := FiberBundle.extend H c
  let F : Fin 2 → TM := ![A,C]
  have hF (i) : SmoothField (F i) x := by
    fin_cases i
    · exact hA
    exact extend_reg c
  have h := D.covariantTensorDerivative_on_fields (form_smooth K hV) F x
    (fun i => (hF i).self_of_nhds.mdifferentiableAt (by simp)) a
  rw [Fin.sum_univ_two] at h
  have he : (fun i => F i x) = ![A x,c] := by
    funext i
    fin_cases i
    · rfl
    exact FiberBundle.extend_apply_self ..
  rw [he] at h
  change D.covariantTensorDerivative (form K V) x ![a,A x,c] =
    mvfderiv Iᵣ (fun y => g.inner y (dbar K V y (A y)) (C y)) x a -
      (g.inner x (dbar K V x (D.connection A x a)) c +
        g.inner x (dbar K V x (A x)) (D.connection C x a)) at h
  rw [h,inner_derivative D (dbar_reg K (Eventually.of_forall hV) hA) (extend_reg c)]
  simp only [C,FiberBundle.extend_apply_self]
  ring

theorem trace_derivative (D : LeviCivitaData g) {S : CovariantTensorEvaluation m X 3}
    (hS : IsSmoothCovariantTensor S) (hW : ContMDiff Iᵣ IT ∞ (T% W))
    (he : ∀ x v, g.inner x (W x) v = g.tensorTrace (k := 1) S x ![v])
    (x : X) (a b : TX x) :
    g.inner x (D.connection W x a) b =
      ∑ i, D.covariantTensorDerivative S x ![a,g.orthonormalBasis x i,
        g.orthonormalBasis x i,b] := by
  have h := D.covariantTensorDerivative_tensorTrace (k := 1) hS x a ![b]
  rw [← show D.covariantTensorDerivative (g.tensorTrace (k := 1) S) x ![a,b] =
    ∑ i, D.covariantTensorDerivative S x ![a,g.orthonormalBasis x i,
      g.orthonormalBasis x i,b] from h]
  let B := FiberBundle.extend H b
  have hfun (y : X) : (fun i : Fin 1 => FiberBundle.extend H (![a,b] i.succ) y) =
      ![B y] := by funext i; fin_cases i; rfl
  have hu (f : Fin 1 → TX x) (c : TX x) : Function.update f 0 c = ![c] := by
    funext i
    fin_cases i
    rfl
  simp only [LeviCivitaData.covariantTensorDerivative,hfun,Fin.sum_univ_one,hu]
  change _ = mvfderiv Iᵣ (fun y => g.tensorTrace (k := 1) S y ![B y]) x a -
    g.tensorTrace (k := 1) S x ![D.connection B x a]
  simp_rw [← he]
  rw [inner_derivative D (Eventually.of_forall hW) (extend_reg b)]
  simp [B]

def secondForm (V : TM) (x : X) (a b c e : TX x) : ℝ :=
  D.covariantTensorDerivative (D.covariantTensorDerivative (form K V)) x ![a,b,c,e]

theorem secondForm_comm (hV : ContMDiff Iᵣ IT ∞ (T% V)) (x : X) (a b c e : TX x) :
    secondForm K V x a b c e - secondForm K V x b a c e =
      g.inner x (D.curvature x a b (dbar K V x c)) e -
      g.inner x (dbar K V x (D.curvature x a b c)) e := by
  have h := D.covariantTensorDerivative_commutator (form_smooth K hV) x a b ![c,e]
  rw [Fin.sum_univ_two] at h
  change secondForm K V x a b c e - secondForm K V x b a c e =
    -(g.inner x (dbar K V x (D.curvature x a b c)) e +
      g.inner x (dbar K V x c) (D.curvature x a b e)) at h
  have h' := D.curvatureTensor_swap_last x a b e (dbar K V x c)
  unfold LeviCivitaData.curvatureTensor at h'
  rw [h,g.symm x (dbar K V x c)]
  linarith only [h']

theorem laplacian_derivative (hθ : ContMDiff Iᵣ R ∞ θ)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (x : X) (a b : TX x) :
    g.inner x (D.connection (weightedLaplacian K θ V) x a) b =
      g.inner x (nabla K V x a (D.gradient θ x)) b +
      g.inner x (dbar K V x (D.connection (D.gradient θ) x a)) b -
      ∑ i, secondForm K V x a (g.orthonormalBasis x i) (g.orthonormalBasis x i) b := by
  let Z := fun x => ∑ i, nabla K V x (g.orthonormalBasis x i) (g.orthonormalBasis x i)
  have he : weightedLaplacian K θ V + Z =
      fun y => dbar K V y (D.gradient θ y) := by
    funext y
    simp [Z,weightedLaplacian]
  have h := D.connection.isCovariantDerivativeOnUniv.add
    ((weightedLaplacian_smooth K hθ hV x).mdifferentiableAt (by simp))
    ((trace_smooth K hV x).mdifferentiableAt (by simp))
  have h₁ := trace_derivative D (D.covariantTensorDerivative_isSmooth (form_smooth K hV))
    (trace_smooth K hV) (trace_inner K hV) x a b
  have hh : D.connection (weightedLaplacian K θ V) x a + D.connection Z x a =
      nabla K V x a (D.gradient θ x) + dbar K V x (D.connection (D.gradient θ) x a) := by
    rw [← add_apply,← h,he]
    exact nabla_field K hV (Eventually.of_forall (D.contMDiff_gradient hθ)) a
  rw [eq_sub_iff_add_eq,← show g.inner x (D.connection Z x a) b = ∑ i,
      secondForm K V x a (g.orthonormalBasis x i) (g.orthonormalBasis x i) b from h₁]
  rw [← add_apply,← map_add,hh,map_add,add_apply]

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
