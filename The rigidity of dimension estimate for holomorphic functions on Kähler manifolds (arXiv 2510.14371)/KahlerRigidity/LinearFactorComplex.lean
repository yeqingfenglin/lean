import KahlerRigidity.LinearFactorCurvature

/-!
# The parallel complex structure on the zero section

The two parallel gradients are conjugate. Their common orthogonal
complement is complex and the induced connection preserves the
restricted complex structure. Its holomorphic bisectional curvatures
are ambient bisectional curvatures.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter Topology PoincareMT PoincareMT.RiemannianMetric
open scoped Manifold ContDiff Bundle ENNReal

namespace KahlerRigidity.LinearFactor.Frame
open Liu

variable {m n : ℕ} {X Z : Type*} [MetricSpace X] [MetricSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) Z] [IsManifold (𝓡 n) ∞ Z]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}
  (S : Frame (n:=n) D Z)

local notation "I₀" => (𝓡 m)
local notation "I₁" => (𝓡 n)
local notation "Iℂ" => 𝓘(ℝ, ℂ)

variable (K : ParallelComplexStructure D)

/-- Restriction of the ambient complex structure using the retraction. -/
def J (x : Z) : TangentSpace I₁ x →L[ℝ] TangentSpace I₁ x :=
  (mfderiv I₀ I₁ S.proj (S.incl x)).comp
    ((K.J (S.incl x)).comp (mfderiv I₁ I₀ S.incl x))

theorem incl_J (hJ : S.Conjugate K) (x : Z) (v : TangentSpace I₁ x) :
    mfderiv I₁ I₀ S.incl x (S.J K x v) =
      K.J (S.incl x) (mfderiv I₁ I₀ S.incl x v) := by
  apply S.horizontal x (K.J (S.incl x) (mfderiv I₁ I₀ S.incl x v))
  · rw [← D.inner_gradient, ← neg_eq_zero, ← K.skew, ← hJ, D.inner_gradient, S.normal_v]
  rw [← D.inner_gradient, hJ, K.isometry, D.inner_gradient, S.normal_u]

theorem smooth_J (W : (x : Z) → TangentSpace I₁ x) (x : Z)
    (hW : ContMDiffAt I₁ (I₁).tangent ∞ (T% W) x) :
    ContMDiffAt I₁ (I₁).tangent ∞ (T% (fun y => S.J K y (W y))) x := by
  let B := fun p => K.J p (S.extend W p)
  have hB : ContMDiffAt I₀ (I₀).tangent ∞ (T% B) (S.incl x) :=
    K.smooth _ _ (S.smooth_extend hW)
  have he : (T% (fun y => S.J K y (W y))) =
      tangentMap I₀ I₁ S.proj ∘ (T% B) ∘ S.incl := by
    funext y
    change (⟨y,S.J K y (W y)⟩ : TangentBundle I₁ Z) =
      ⟨S.proj (S.incl y), mfderiv I₀ I₁ S.proj (S.incl y) (K.J (S.incl y) (S.extend W (S.incl y)))⟩
    rw [S.extend_incl]
    apply Bundle.TotalSpace.ext (S.proj_incl y).symm
    exact HEq.rfl
  rw [he]
  exact (S.smooth_proj.contMDiff_tangentMap (m:=∞) (by simp)).contMDiffAt.comp x
    (hB.comp x (S.smooth_incl x))

variable (D' : LeviCivitaData S.metricZ)

theorem parallel_J (hJ : S.Conjugate K)
    (W : (x : Z) → TangentSpace I₁ x) (x : Z)
    (hW : ContMDiffAt I₁ (I₁).tangent ∞ (T% W) x) (w : TangentSpace I₁ x) :
    D'.connection (fun y => S.J K y (W y)) x w = S.J K x (D'.connection W x w) := by
  let B := fun p => K.J p (S.extend W p)
  have hB : ContMDiffAt I₀ (I₀).tangent ∞ (T% B) (S.incl x) :=
    K.smooth _ _ (S.smooth_extend hW)
  have hr : S.Related (fun y => S.J K y (W y)) B x := by
    apply Eventually.of_forall
    intro y
    unfold B
    rw [S.incl_J K hJ,S.extend_incl]
  apply S.inj x
  rw [S.incl_J K hJ,
    S.connection D' ((S.smooth_J K W x hW).mdifferentiableAt (by simp))
      (hB.mdifferentiableAt (by simp)) hr,
    S.connection D' (hW.mdifferentiableAt (by simp))
      ((S.smooth_extend hW).mdifferentiableAt (by simp)) (S.related_extend W x)]
  exact K.parallel _ _ (S.smooth_extend hW) _

/-- Parallel orthogonal complex structure for the induced metric. -/
def structureJ (hJ : S.Conjugate K) : ParallelComplexStructure D' where
  J := S.J K
  sq x v := by
    apply S.inj x
    rw [S.incl_J K hJ, S.incl_J K hJ, K.sq, map_neg]
  isometry x v w := by
    rw [S.inner,S.inner,S.incl_J K hJ,S.incl_J K hJ,K.isometry]
  smooth := S.smooth_J K
  parallel := S.parallel_J K D' hJ

theorem nonnegative (hJ : S.Conjugate K) (hb : K.NonnegativeBisectional) :
    (S.structureJ K D' hJ).NonnegativeBisectional := by
  intro x v w
  change 0 ≤ D'.curvatureTensor x v (S.J K x v) w (S.J K x w)
  rw [S.curvatureTensor D', S.incl_J K hJ, S.incl_J K hJ]
  exact hb _ _ _

end KahlerRigidity.LinearFactor.Frame
