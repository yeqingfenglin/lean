import KahlerRigidity.VectorBochnerTranspose

/-! # The Hessian term as a sum over complex lines -/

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

def hessianEnergy (θ : X → ℝ) (V : TM) (x : X) : ℝ :=
  ∑ i, g.inner x (dbar K V x (D.connection (D.gradient θ) x (g.orthonormalBasis x i)))
    (dbar K V x (g.orthonormalBasis x i))

theorem hessianEnergy_lower (hθ : ContMDiff Iᵣ R ∞ θ)
    (V : TM) (x : X) {B : ℝ} (hle : ∀ v, B * g.inner x v v ≤ K.planeTrace θ x v) :
    B * energy K V V x ≤ 2 * hessianEnergy K θ V x := by
  let e := g.orthonormalBasis x
  let U := dbar K V x
  let L := transpose g x U
  let Z := D.connection (D.gradient θ) x
  let F : TX x →ₗ[ℝ] TX x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b => g.inner x (Z a) (L b))
      (by intros; simp [map_add]) (by intros; simp)
      (by intros; simp [map_add]) (by intros; simp)
  let G : TX x →ₗ[ℝ] TX x →ₗ[ℝ] ℝ := F.comp L
  have he : hessianEnergy K θ V x = ∑ i, G (e i) (e i) := by
    refine Eq.trans ?_ (transfer_trace g x U F)
    exact Finset.sum_congr rfl fun _ _ => transpose_right g x U _ _
  have hr : (∑ i, G (e i) (e i)) = ∑ i, G (K.J x (e i)) (K.J x (e i)) :=
    rotated_trace K x G
  rw [← sum_transpose_norm,he,two_mul]
  nth_rw 2 [hr]
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  change B * g.inner x (L (e i)) (L (e i)) ≤
    g.inner x (Z (L (e i))) (L (e i)) +
    g.inner x (Z (L (K.J x (e i)))) (L (K.J x (e i)))
  have hanti : L (K.J x (e i)) = -K.J x (L (e i)) := transpose_anti K V x _
  simp only [hanti,map_neg,neg_apply,neg_neg]
  simpa only [planeTrace,D.hessian_eq_inner_connection_gradient (hθ x)] using hle (L (e i))

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
