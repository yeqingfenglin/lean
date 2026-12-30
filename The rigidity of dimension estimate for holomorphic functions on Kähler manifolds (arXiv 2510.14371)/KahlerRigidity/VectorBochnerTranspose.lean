import KahlerRigidity.VectorBochnerProduct

/-!
# Moving an endomorphism across a metric contraction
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

def transpose (g : RiemannianMetric m X) (x : X) (U : TX x →L[ℝ] TX x) :
    TX x →ₗ[ℝ] TX x where
  toFun a := (g.inner x).inverse ((g.inner x a).comp U)
  map_add' := by
    intro a b
    rw [map_add,ContinuousLinearMap.add_comp,map_add]
  map_smul' := by
    intro c a
    rw [map_smul,ContinuousLinearMap.smul_comp,map_smul]
    rfl

theorem transpose_inner (g : RiemannianMetric m X) (x : X)
    (U : TX x →L[ℝ] TX x) (a b : TX x) :
    g.inner x (transpose g x U a) b = g.inner x a (U b) :=
  congrArg (fun L : TX x →L[ℝ] ℝ => L b)
    ((g.inner_isInvertible x).self_apply_inverse ((g.inner x a).comp U))

theorem transpose_right (g : RiemannianMetric m X) (x : X)
    (U : TX x →L[ℝ] TX x) (a b : TX x) :
    g.inner x (U a) b = g.inner x a (transpose g x U b) := by
  rw [g.symm x (U a),← transpose_inner,g.symm x (transpose g x U b)]

theorem transpose_anti (V : TM) (x : X) (a : TX x) :
    transpose g x (dbar K V x) (K.J x a) =
      -K.J x (transpose g x (dbar K V x) a) := by
  apply (g.inner_isInvertible x).injective
  ext b
  rw [transpose_inner,map_neg (g.inner x)]
  change _ = -g.inner x (K.J x (transpose g x (dbar K V x) a)) b
  rw [K.skew,K.skew,transpose_inner,dbar_anti,map_neg]
  ring

theorem transfer_trace (g : RiemannianMetric m X) (x : X)
    (U : TX x →L[ℝ] TX x) (F : TX x →ₗ[ℝ] TX x →ₗ[ℝ] ℝ) :
    (∑ i, F (g.orthonormalBasis x i) (U (g.orthonormalBasis x i))) =
      ∑ i, F (transpose g x U (g.orthonormalBasis x i)) (g.orthonormalBasis x i) := by
  let e := g.orthonormalBasis x
  have h (a b : TX x) : F a (U b) = ∑ j, g.inner x (e j) (U b) * F a (e j) := by
    conv_lhs => rw [← resolve_metric g x (U b)]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,smul_eq_mul,g.symm x (U b)]
  have h' (a b : TX x) : F (transpose g x U a) b =
      ∑ i, g.inner x a (U (e i)) * F (e i) b := by
    conv_lhs => rw [← resolve_metric g x (transpose g x U a)]
    rw [map_sum,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul,transpose_inner]
  simp_rw [h,h']
  rw [Finset.sum_comm]

theorem sum_transpose_norm (V : TM) (x : X) :
    let L := transpose g x (dbar K V x)
    (∑ i, g.inner x (L (g.orthonormalBasis x i)) (L (g.orthonormalBasis x i))) =
      energy K V V x := by
  intro L
  let F : TX x →ₗ[ℝ] TX x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b => g.inner x (dbar K V x a) b)
      (by intros; simp [map_add]) (by intros; simp)
      (by intros; simp [map_add]) (by intros; simp)
  refine Eq.trans ?_ (transfer_trace g x (dbar K V x) F).symm
  exact Finset.sum_congr rfl fun i _ => (transpose_right g x _ _ _).symm

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
