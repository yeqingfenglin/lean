import KahlerRigidity.LinearFactorConnection

/-!
# Restriction of curvature to the fiber

Differentiate the identity for related fields a second time. The
curvature commutator and its metric contraction restrict without
extrinsic correction terms.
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

open VectorField

variable (D' : LeviCivitaData S.metricZ)
  {T W R : (x : Z) → TangentSpace (𝓡 n) x}
  {A B C : (p : X) → TangentSpace (𝓡 m) p} {x : Z}

private theorem extend_connection
    (hW : ContMDiffAt I₁ (I₁).tangent ∞ (T% W) x) :
    S.Related (D'.covariantDerivativeOnFields T W)
      (D.covariantDerivativeOnFields (S.extend T) (S.extend W)) x := by
  have hw := LeviCivitaData.eventually_mdifferentiableAt_of_contMDiffAt hW
  have hw' := LeviCivitaData.eventually_mdifferentiableAt_of_contMDiffAt (S.smooth_extend hW)
  filter_upwards [hw, (S.smooth_incl x).continuousAt.eventually hw'] with y hy hy'
  unfold LeviCivitaData.covariantDerivativeOnFields
  rw [S.extend_incl T]
  exact S.connection D' hy hy' (S.related_extend W y) _

private theorem curvature_fields
    (hT : ContMDiffAt I₁ (I₁).tangent ∞ (T% T) x)
    (hW : ContMDiffAt I₁ (I₁).tangent ∞ (T% W) x)
    (hR : ContMDiffAt I₁ (I₁).tangent ∞ (T% R) x) :
    mfderiv I₁ I₀ S.incl x (D'.curvatureOnFields T W R x) =
      D.curvatureOnFields (S.extend T) (S.extend W) (S.extend R) (S.incl x) := by
  have ht := S.smooth_extend hT
  have hw := S.smooth_extend hW
  have hr := S.smooth_extend hR
  have h₁ := S.connection D'
    ((D'.contMDiffAt_covariantDerivativeOnFields hW hR).mdifferentiableAt (by simp))
    ((D.contMDiffAt_covariantDerivativeOnFields hw hr).mdifferentiableAt (by simp))
    (S.extend_connection (T:=W) D' hR) (T x)
  have h₂ := S.connection D'
    ((D'.contMDiffAt_covariantDerivativeOnFields hT hR).mdifferentiableAt (by simp))
    ((D.contMDiffAt_covariantDerivativeOnFields ht hr).mdifferentiableAt (by simp))
    (S.extend_connection (T:=T) D' hR) (W x)
  have h₃ := S.connection D' (hR.mdifferentiableAt (by simp))
    (hr.mdifferentiableAt (by simp)) (S.related_extend R x) (mlieBracket I₁ T W x)
  have h₄ := S.related_bracket (hT.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp))
    (ht.mdifferentiableAt (by simp)) (hw.mdifferentiableAt (by simp))
    (S.related_extend T x) (S.related_extend W x)
  unfold LeviCivitaData.covariantDerivativeOnFields at h₁ h₂
  unfold LeviCivitaData.curvatureOnFields
  rw [map_sub,map_sub,h₁,h₂,h₃,h₄,S.extend_incl,S.extend_incl]

/-- Gauss identity for the totally geodesic level set. -/
theorem curvature (x : Z) (u v w : TangentSpace I₁ x) :
    mfderiv I₁ I₀ S.incl x (D'.curvature x u v w) =
      D.curvature (S.incl x) (mfderiv I₁ I₀ S.incl x u) (mfderiv I₁ I₀ S.incl x v)
        (mfderiv I₁ I₀ S.incl x w) := by
  have hs (y : TangentSpace I₁ x) : ContMDiffAt I₁ (I₁).tangent ∞
      (T% (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) y)) x :=
    FiberBundle.contMDiffAt_extend I₁ _ _
  have h := S.curvature_fields D' (hs u) (hs v) (hs w)
  rw [D.curvatureOnFields_eq_curvature_manifold (S.smooth_extend (hs u))
    (S.smooth_extend (hs v)) (S.smooth_extend (hs w))] at h
  simp only [S.extend_incl,FiberBundle.extend_apply_self] at h
  exact h

theorem curvatureTensor (x : Z) (u v w z : TangentSpace I₁ x) :
    D'.curvatureTensor x u v w z =
      D.curvatureTensor (S.incl x) (mfderiv I₁ I₀ S.incl x u)
        (mfderiv I₁ I₀ S.incl x v) (mfderiv I₁ I₀ S.incl x w) (mfderiv I₁ I₀ S.incl x z) := by
  unfold LeviCivitaData.curvatureTensor
  rw [S.inner,S.curvature D']

end KahlerRigidity.LinearFactor.Frame
