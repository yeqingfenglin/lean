import KahlerRigidity.VectorBochnerLinear
import KahlerRigidity.VectorBochnerFlux

/-! # Leibniz rule for the weighted tangent-bundle Laplacian -/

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

variable {f : X → ℝ}

theorem ddField_smul (D : LeviCivitaData g) (hf : ContMDiff Iᵣ R ∞ f)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (A : TM) {B : TM} (hB : SmoothField B x) :
    ddField D A B (f • V) x =
      f x • ddField D A B V x +
      mvfderiv Iᵣ f x (A x) • D.connection V x (B x) +
      mvfderiv Iᵣ f x (B x) • D.connection V x (A x) +
      D.hessian f x (A x) (B x) • V x := by
  let L := fun y => mvfderiv Iᵣ f y (B y)
  let W := D.covariantDerivativeOnFields B V
  have hW : ContMDiffAt Iᵣ IT ∞ (T% W) x :=
    D.contMDiffAt_covariantDerivativeOnFields hB.self_of_nhds (hV x)
  have hL : ContMDiffAt Iᵣ R ∞ L x :=
    LeviCivitaData.contMDiffAt_mvfderiv_apply (hf x) hB.self_of_nhds
  have hv := (hV x).mdifferentiableAt (by simp)
  have hf' := (hf x).mdifferentiableAt (by simp)
  have h := D.connection.isCovariantDerivativeOnUniv
  have he : D.covariantDerivativeOnFields B (f • V) = f • W + L • V := by
    funext y
    rw [LeviCivitaData.covariantDerivativeOnFields,h.leibniz
      ((hV y).mdifferentiableAt (by simp)) ((hf y).mdifferentiableAt (by simp))]
    rfl
  have he' := h.add (((hf x).smul_section hW).mdifferentiableAt (by simp))
    ((hL.smul_section (hV x)).mdifferentiableAt (by simp))
  have hess : D.hessian f x (A x) (B x) =
      mvfderiv Iᵣ L x (A x) - mvfderiv Iᵣ f x (D.connection B x (A x)) :=
    (D.hessian_eq_inner_connection_gradient (hf x) _ _).trans
      (D.hessianOnFields_eq_inner_connection_gradient (hf x) A
        (hB.self_of_nhds.mdifferentiableAt (by simp))).symm
  unfold ddField
  rw [he,he',h.leibniz (hW.mdifferentiableAt (by simp)) hf',
    h.leibniz hv (hL.mdifferentiableAt (by simp)),h.leibniz hv hf',hess]
  simp only [W,L,LeviCivitaData.covariantDerivativeOnFields,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_sub,sub_smul]
  abel

def productCross (f : X → ℝ) (V : TM) (x : X) (a b : TX x) : TX x :=
  mvfderiv Iᵣ f x a • K.J x (D.connection V x (K.J x b)) +
  mvfderiv Iᵣ f x (K.J x b) • K.J x (D.connection V x a) +
  g.inner x (D.connection (D.gradient f) x a) (K.J x b) • K.J x (V x)

theorem nabla_smul (hf : ContMDiff Iᵣ R ∞ f) (hV : ContMDiff Iᵣ IT ∞ (T% V))
    (x : X) (a : TX x) :
    nabla K (f • V) x a a =
      f x • nabla K V x a a +
      (2:ℝ) • (mvfderiv Iᵣ f x a • D.connection V x a) +
      g.inner x (D.connection (D.gradient f) x a) a • V x + productCross K f V x a a := by
  let A := FiberBundle.extend H a
  have hA : SmoothField A x := extend_reg a
  have h : A x = a := FiberBundle.extend_apply_self ..
  have hs : ContMDiff Iᵣ IT ∞ (T% (f • V)) := fun y => (hf y).smul_section (hV y)
  rw [← h,nabla_ddField K hs A hA,nabla_ddField K hV A hA,
    ddField_smul D hf hV A hA,ddField_smul D hf hV A (K.rotate_reg hA)]
  simp only [productCross,rotate,D.hessian_eq_inner_connection_gradient (hf x),
    map_add,map_smul,smul_add,two_smul]
  abel

theorem productCross_zero (hf : ContMDiff Iᵣ R ∞ f) (V : TM) (x : X) :
    (∑ i, productCross K f V x (g.orthonormalBasis x i) (g.orthonormalBasis x i)) = 0 := by
  have hs (a : TX x) : productCross K f V x (K.J x a) (K.J x a) =
      -productCross K f V x a a := by
    unfold productCross
    simp only [K.sq,map_neg,neg_smul,smul_neg]
    simp only [← D.hessian_eq_inner_connection_gradient (hf x)]
    rw [D.hessian_symm hf x (K.J x a) a]
    abel
  apply (g.inner_isInvertible x).injective
  ext w
  let F : TX x →ₗ[ℝ] TX x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b => g.inner x (productCross K f V x a b) w)
      (by intros; simp only [productCross,map_add,add_smul,smul_add,add_apply]; abel)
      (by intros; simp only [productCross,map_smul,smul_apply,smul_add,map_add,add_apply]; module)
      (by intros; simp only [productCross,map_add,add_smul,smul_add,add_apply]; abel)
      (by intros; simp only [productCross,map_smul,smul_apply,smul_add,map_add,add_apply]; module)
  have h := rotated_trace K x F
  simp only [F,LinearMap.mk₂_apply,hs,map_neg,neg_apply,Finset.sum_neg_distrib] at h
  rw [map_sum,sum_apply,map_zero,zero_apply]
  linarith only [h]

theorem resolve_metric (g : RiemannianMetric m X) (x : X) (a : TX x) :
    (∑ i, g.inner x a (g.orthonormalBasis x i) • g.orthonormalBasis x i) = a := by
  let _ : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  refine Eq.trans ?_ ((g.orthonormalBasis x).sum_repr a)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [OrthonormalBasis.repr_apply_apply]
  exact congrArg (fun c : ℝ => c • g.orthonormalBasis x i) (g.symm x a _)

theorem weightedLaplacian_smul (θ : X → ℝ) (hf : ContMDiff Iᵣ R ∞ f)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (x : X) :
    weightedLaplacian K θ (f • V) x =
      f x • weightedLaplacian K θ V x +
      (-D.laplacian f x + g.inner x (D.gradient θ x) (D.gradient f x)) • V x +
      g.inner x (D.gradient f x) (K.J x (D.gradient θ x)) • K.J x (V x) -
      (2:ℝ) • D.connection V x (D.gradient f x) := by
  have h : (∑ i, mvfderiv Iᵣ f x (g.orthonormalBasis x i) •
      D.connection V x (g.orthonormalBasis x i)) = D.connection V x (D.gradient f x) := by
    simp_rw [← D.inner_gradient,← map_smul,← map_sum,resolve_metric]
  unfold weightedLaplacian
  simp_rw [nabla_smul K hf hV,Finset.sum_add_distrib,← Finset.smul_sum,
    ← Finset.sum_smul,h,productCross_zero K hf V x]
  rw [dbar_smul K hf hV,D.laplacian_eq_sum_inner_connection_gradient (hf x),
    g.symm x (D.gradient θ x),D.inner_gradient,D.inner_gradient]
  simp only [smul_add,smul_neg,add_smul,neg_smul]
  abel

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
