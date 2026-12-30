import KahlerRigidity.VectorBochnerSmooth

/-!
# First divergence identity for tangent fields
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

theorem rotated_trace (x : X) (B : TX x →ₗ[ℝ] TX x →ₗ[ℝ] ℝ) :
    (∑ i, B (g.orthonormalBasis x i) (g.orthonormalBasis x i)) =
      ∑ i, B (K.J x (g.orthonormalBasis x i)) (K.J x (g.orthonormalBasis x i)) := by
  let _ : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  let e : TX x ≃ₗ[ℝ] TX x :=
    { (K.J x).toLinearMap with
      invFun := fun w => -(K.J x w)
      left_inv := fun w => by simp [K.sq]
      right_inv := fun w => by simp [K.sq] }
  let c := b.toBasis.map e
  have hc : Orthonormal ℝ c := by
    apply orthonormal_iff_ite.mpr
    intro i j
    change g.inner x (K.J x (b i)) (K.J x (b j)) = _
    rw [K.isometry]
    exact b.inner_eq_ite i j
  let d := c.toOrthonormalBasis hc
  have hd (i) : d i = K.J x (b i) := by simp [d,c,e]
  simpa only [hd] using bilinear_sum_orthonormalBasis_eq B b d

theorem energy_half (V W : TM) (x : X) :
    (1/2 : ℝ) * energy K V W x =
      ∑ i, g.inner x (D.connection V x (g.orthonormalBasis x i))
        (dbar K W x (g.orthonormalBasis x i)) := by
  let B : TX x →ₗ[ℝ] TX x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b => g.inner x (D.connection V x a) (dbar K W x b))
      (by intros; simp [map_add]) (by intros; simp)
      (by intros; simp [map_add]) (by intros; simp)
  have he (a : TX x) :
      g.inner x (dbar K V x a) (dbar K W x a) = B a a + B (K.J x a) (K.J x a) := by
    rw [dbar_apply K V]
    simp only [map_add,add_apply,K.skew,B,LinearMap.mk₂_apply,dbar_anti,map_neg]
  unfold energy
  simp_rw [he,Finset.sum_add_distrib,← rotated_trace K x B]
  change _ = ∑ i, B (g.orthonormalBasis x i) (g.orthonormalBasis x i)
  ring

def pairFlux (V W : TM) (x : X) : TX x :=
  (g.inner x).inverse ((g.inner x (V x)).comp (dbar K W x))

theorem pairFlux_inner (V W : TM) (x : X) (a : TX x) :
    g.inner x (pairFlux K V W x) a = g.inner x (V x) (dbar K W x a) :=
  congrArg (fun L : TX x →L[ℝ] ℝ => L a)
    ((g.inner_isInvertible x).self_apply_inverse ((g.inner x (V x)).comp (dbar K W x)))

theorem pairFlux_smooth (hV : ContMDiff Iᵣ IT ∞ (T% V))
    (hW : ContMDiff Iᵣ IT ∞ (T% W)) : ContMDiff Iᵣ IT ∞ (T% (pairFlux K V W)) := by
  intro x
  apply smooth_of_inner g
  intro A hA
  simp_rw [pairFlux_inner]
  have hi := ((g.contMDiff x).clm_bundle_apply (hV x)).clm_bundle_apply
    (dbar_smoothAt K (hW x) hA)
  simpa using (Bundle.contMDiffAt_totalSpace.mp hi).2

theorem pairFlux_support (V : TM) (hW : ContMDiff Iᵣ IT ∞ (T% W))
    (hc : HasCompactSupport W) : HasCompactSupport (pairFlux K V W) := by
  refine HasCompactSupport.of_support_subset_isCompact hc.isCompact fun x hx => ?_
  by_contra hn
  exact hx (by simp [pairFlux,dbar_zero K hW hn])

theorem pairFlux_derivative (hV : ContMDiff Iᵣ IT ∞ (T% V))
    (hW : ContMDiff Iᵣ IT ∞ (T% W)) (x : X) (a b : TX x) :
    g.inner x (D.connection (pairFlux K V W) x a) b =
      g.inner x (D.connection V x a) (dbar K W x b) + g.inner x (V x) (nabla K W x a b) := by
  let B := FiberBundle.extend H b
  have h : (fun y => g.inner y (pairFlux K V W y) (B y)) =
      fun y => g.inner y (V y) (dbar K W y (B y)) :=
    funext fun y => pairFlux_inner K _ _ _ _
  have he := congrArg (fun f => mvfderiv Iᵣ f x a) h
  rw [inner_derivative D (Eventually.of_forall (pairFlux_smooth K hV hW)) (extend_reg b),
    inner_derivative D (Eventually.of_forall hV)
      (dbar_reg K (Eventually.of_forall hW) (extend_reg b)),pairFlux_inner] at he
  simp only [nabla,FiberBundle.extend_apply_self,map_sub] at he ⊢
  linarith only [he]

theorem adjoint_pairFlux (θ : X → ℝ) (hV : ContMDiff Iᵣ IT ∞ (T% V))
    (hW : ContMDiff Iᵣ IT ∞ (T% W)) (x : X) :
    UniformWeight.adjoint D θ (pairFlux K V W) x =
      g.inner x (V x) (weightedLaplacian K θ W x) - (1/2)*energy K V W x := by
  rw [UniformWeight.adjoint,UniformWeight.divergence_eq_sum,← D.inner_gradient,g.symm x,
    pairFlux_inner,energy_half]
  simp only [pairFlux_derivative K hV hW,Finset.sum_add_distrib,weightedLaplacian,
    map_add,map_neg,map_sum]
  ring

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
