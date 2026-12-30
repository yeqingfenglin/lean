import KahlerRigidity.ContactCovariant
import KahlerRigidity.NullTangent

/-! # Convergence of bisectional curvature in a moving exponential frame -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter PoincareMT PoincareMT.RiemannianMetric PoincareMT.CoordinateExponential
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {m n d : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "T" => TangentSpace (𝓡 m)
local notation "I₀" => 𝓡 m
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Cₙ" => (Fin n → ℂ)

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

namespace ContactFrame

variable {B : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin m)) X}

/-- Inverse differential of the inverse chart, expressed at the point
of the manifold so that it defines a genuine field. -/
def frame (B : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin m)) X)
    (x : X) : E →L[ℝ] T x :=
  (mfderiv I₀ I₀ B.symm x).inverse

omit [IsManifold (𝓡 m) ∞ X] in
theorem frame_apply (hB : B.MDifferentiable I₀ I₀) {v : E} (hv : v ∈ B.source)
    (a : E) : frame B (B v) a = mfderiv I₀ I₀ B v a := by
  have hi : (mfderiv I₀ I₀ B.symm (B v)).IsInvertible :=
    ⟨hB.symm.mfderiv (B.map_source hv),rfl⟩
  apply hi.injective
  exact (hi.self_apply_inverse a).trans
    (congrArg (fun L => L a) (hB.symm_comp_deriv hv)).symm

theorem smooth_frame (hB : B.MDifferentiable I₀ I₀)
    (hBi : ContMDiffOn I₀ I₀ ∞ B.symm B.target) {x : X} (hx : x ∈ B.target)
    (a : E) : SmoothField (fun y => frame B y a) x := by
  filter_upwards [B.open_target.mem_nhds hx] with y hy
  have hi : (mfderiv I₀ I₀ B.symm y).IsInvertible := ⟨hB.symm.mfderiv hy,rfl⟩
  have hs : ContMDiffAt I₀ ((𝓡 m).prod I₀) ∞
      (T% (show (z : E) → T z from fun _ => a)) (B.symm y) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  exact hs.mpullback_vectorField_preimage
    (hBi.contMDiffAt (B.open_target.mem_nhds hy)) hi (by simp)

omit [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X] in
/-- Joint continuity along sequences follows by expanding both moving
arguments in the same fixed orthonormal basis. -/
private theorem tendsto_form (M : X → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    {p : X} (hM : ∀ a b, ContinuousAt (fun y => M y a b) p)
    {x : ℕ → X} (hx : Tendsto x atTop (𝓝 p))
    {a : ℕ → E} {u : E} (ha : Tendsto a atTop (𝓝 u)) :
    Tendsto (fun i => M (x i) (a i) (a i)) atTop (𝓝 (M p u u)) := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  have heq (y : X) (v : E) :
      M y v v = ∑ i, ∑ j, b.repr v i * (b.repr v j * M y (b j) (b i)) := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
  simp_rw [heq]
  have hr (i) : Tendsto (fun k => b.repr (a k) i) atTop (𝓝 (b.repr u i)) := by
    simp only [b.repr_apply_apply]
    exact tendsto_const_nhds.inner ha
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact (hr i).mul ((hr j).mul ((hM _ _).tendsto.comp hx))

private theorem frame_form (B : OpenPartialHomeomorph E X) (y : X) (w : T y) :
    ∃ M : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, ∀ a b,
      M a b = D.curvatureTensor y (frame B y a) (K.J y (frame B y b)) w (K.J y w) := by
  refine ⟨LinearMap.mk₂ ℝ
    (fun a b : E => D.curvatureTensor y (frame B y a) (K.J y (frame B y b)) w (K.J y w))
    ?_ ?_ ?_ ?_, fun _ _ => rfl⟩
  · intros; rw [map_add,D.curvatureTensor_add_first]
  · intros; rw [map_smul,D.curvatureTensor_smul_first,smul_eq_mul]
  · intros; rw [map_add,map_add,D.curvatureTensor_add_second]
  · intros; rw [map_smul,map_smul,D.curvatureTensor_smul_second,smul_eq_mul]

theorem null_frame_limit (hB : B.MDifferentiable I₀ I₀)
    (hBi : ContMDiffOn I₀ I₀ ∞ B.symm B.target) {p : X} (hp : p ∈ B.target)
    {x : ℕ → X} (hx : Tendsto x atTop (𝓝 p))
    {a : ℕ → E} {u : E} (ha : Tendsto a atTop (𝓝 u))
    (hz : ∀ i w, D.curvatureTensor (x i) (frame B (x i) (a i))
      (K.J (x i) (frame B (x i) (a i))) w (K.J (x i) w) = 0) :
    ∀ w, D.curvatureTensor p (frame B p u) (K.J p (frame B p u)) w (K.J p w) = 0 := by
  intro w
  obtain ⟨W,hW,rfl,_⟩ := normal_field D p w
  choose M hM' using fun y => frame_form K B y (W y)
  have hM (v w : E) : ContinuousAt (fun y => M y v w) p := by
    have h := curvature_reg D (smooth_frame hB hBi hp v)
      (K.rotate_reg (smooth_frame hB hBi hp w)) hW (K.rotate_reg hW)
    simp only [hM']
    exact h.self_of_nhds.continuousAt
  have ht := tendsto_form M hM hx ha
  simp only [hM'] at ht
  exact tendsto_nhds_unique ht
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hz i (W (x i))).symm))

end ContactFrame

end KahlerRigidity.Liu.ParallelComplexStructure
