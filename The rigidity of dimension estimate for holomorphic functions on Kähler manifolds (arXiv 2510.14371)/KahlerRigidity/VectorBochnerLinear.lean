import KahlerRigidity.VectorBochnerDerivative

/-! # Real linearity and multiplication by a scalar function -/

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

theorem dbar_add (hV : ContMDiff Iᵣ IT ∞ (T% V))
    (hW : ContMDiff Iᵣ IT ∞ (T% W)) : dbar K (V + W) = dbar K V + dbar K W := by
  funext x
  ext v
  have h := D.connection.isCovariantDerivativeOnUniv.add
    ((hV x).mdifferentiableAt (by simp)) ((hW x).mdifferentiableAt (by simp))
  simp only [Pi.add_apply,dbar_apply,add_apply,h,map_add]
  abel

theorem dbar_const_smul (c : ℝ) (hV : ContMDiff Iᵣ IT ∞ (T% V)) :
    dbar K (c • V) = c • dbar K V := by
  funext x
  ext v
  have h := D.connection.isCovariantDerivativeOnUniv.smul_const c
    ((hV x).mdifferentiableAt (by simp))
  simp only [Pi.smul_apply,dbar_apply,smul_apply,h,map_smul,smul_add]

theorem nabla_add (hV : ContMDiff Iᵣ IT ∞ (T% V)) (hW : ContMDiff Iᵣ IT ∞ (T% W))
    (x : X) (a b : TX x) :
    nabla K (V+W) x a b = nabla K V x a b + nabla K W x a b := by
  let B := FiberBundle.extend H b
  have h := D.connection.isCovariantDerivativeOnUniv.add
    ((dbar_smoothAt K (hV x) (extend_reg b).self_of_nhds).mdifferentiableAt (by simp))
    ((dbar_smoothAt K (hW x) (extend_reg b).self_of_nhds).mdifferentiableAt (by simp))
  have he : (fun y => dbar K (V+W) y (B y)) = (fun y => dbar K V y (B y)) +
      (fun y => dbar K W y (B y)) := by rw [dbar_add K hV hW]; rfl
  unfold nabla
  dsimp only
  rw [he,h,dbar_add K hV hW]
  simp only [Pi.add_apply,add_apply]
  abel

theorem nabla_const_smul (c : ℝ) (hV : ContMDiff Iᵣ IT ∞ (T% V))
    (x : X) (a b : TX x) :
    nabla K (c • V) x a b = c • nabla K V x a b := by
  let B := FiberBundle.extend H b
  have h := D.connection.isCovariantDerivativeOnUniv.smul_const c
    ((dbar_smoothAt K (hV x) (extend_reg b).self_of_nhds).mdifferentiableAt (by simp))
  have he : (fun y => dbar K (c • V) y (B y)) = c • (fun y => dbar K V y (B y)) := by
    rw [dbar_const_smul K c hV]; rfl
  unfold nabla
  dsimp only
  rw [he,h,dbar_const_smul K c hV]
  simp only [Pi.smul_apply,smul_apply,smul_sub]

theorem weightedLaplacian_add (θ : X → ℝ) (hV : ContMDiff Iᵣ IT ∞ (T% V))
    (hW : ContMDiff Iᵣ IT ∞ (T% W)) :
    weightedLaplacian K θ (V + W) = weightedLaplacian K θ V + weightedLaplacian K θ W := by
  funext x
  simp only [weightedLaplacian,nabla_add K hV hW,dbar_add K hV hW,Pi.add_apply,add_apply,
    Finset.sum_add_distrib]
  abel

theorem weightedLaplacian_const_smul (θ : X → ℝ) (c : ℝ) (hV : ContMDiff Iᵣ IT ∞ (T% V)) :
    weightedLaplacian K θ (c • V) = c • weightedLaplacian K θ V := by
  funext x
  simp only [weightedLaplacian,nabla_const_smul K c hV,dbar_const_smul K c hV,Pi.smul_apply,
    smul_apply,smul_add,smul_neg,Finset.smul_sum]

theorem dbar_smul {f : X → ℝ} (hf : ContMDiff Iᵣ R ∞ f)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (x : X) (v : TX x) :
    dbar K (f • V) x v = f x • dbar K V x v +
      mvfderiv Iᵣ f x v • V x + mvfderiv Iᵣ f x (K.J x v) • K.J x (V x) := by
  have h := D.connection.isCovariantDerivativeOnUniv.leibniz
    ((hV x).mdifferentiableAt (by simp)) ((hf x).mdifferentiableAt (by simp))
  simp only [dbar_apply, h,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    map_add,map_smul,smul_add]
  abel

theorem nabla_ddField (hV : ContMDiff Iᵣ IT ∞ (T% V))
    {B : TM} (A : TM) (hB : SmoothField B x) :
    nabla K V x (A x) (B x) = ddField D A B V x + K.J x (ddField D A (K.rotate B) V x) := by
  have h₁ := D.contMDiffAt_covariantDerivativeOnFields hB.self_of_nhds (hV x)
  have h₂ := D.contMDiffAt_covariantDerivativeOnFields (K.smooth B x hB.self_of_nhds) (hV x)
  have h := D.connection.isCovariantDerivativeOnUniv.add
    (h₁.mdifferentiableAt (by simp)) ((K.smooth _ _ h₂).mdifferentiableAt (by simp))
  have he : (fun y => dbar K V y (B y)) =
      D.covariantDerivativeOnFields B V +
        K.rotate (D.covariantDerivativeOnFields (K.rotate B) V) := rfl
  have h' := nabla_field K hV hB (A x)
  unfold rotate at he
  rw [he,h,add_apply] at h'
  have hr := K.parallel _ _ h₂ (A x)
  have hr' := K.parallel _ _ hB.self_of_nhds (A x)
  unfold ddField rotate
  unfold LeviCivitaData.covariantDerivativeOnFields at h' hr ⊢
  simp only [dbar_apply,map_sub] at h' ⊢
  rw [hr] at h'
  rw [hr']
  exact (eq_sub_of_add_eq h'.symm).trans (by abel)

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
