import KahlerRigidity.LinearFactorBracket

/-!
# The inclusion is totally geodesic

The Koszul formula and naturality of the Lie bracket identify the
tangential component of the ambient covariant derivative. Its two
normal components vanish because both gradient fields are parallel.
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

variable {T W R : (x : Z) → TangentSpace (𝓡 n) x}
  {A B C : (p : X) → TangentSpace (𝓡 m) p} {x : Z}

private theorem diff_inner {p : X}
    (hA : MDifferentiableAt I₀ (I₀).tangent (T% A) p)
    (hB : MDifferentiableAt I₀ (I₀).tangent (T% B) p) :
    MDifferentiableAt I₀ 𝓘(ℝ, ℝ) (fun y => g.inner y (A y) (B y)) p := by
  have hA' := ((g.contMDiff p).mdifferentiableAt (by simp)).clm_bundle_apply hA
  have hAB := hA'.clm_bundle_apply hB
  simpa using (mdifferentiableAt_totalSpace (𝓡 m) _).mp hAB |>.2

private theorem normal_derivative {f : X → ℝ} (P : ParallelTranslation D f)
    (hn : ∀ y v, mvfderiv I₀ f (S.incl y) (mfderiv I₁ I₀ S.incl y v) = 0)
    (hB : MDifferentiableAt I₀ (I₀).tangent (T% B) (S.incl x))
    (rW : S.Related W B x) (w : TangentSpace I₁ x) :
    mvfderiv I₀ f (S.incl x)
      (D.connection B (S.incl x) (mfderiv I₁ I₀ S.incl x w)) = 0 := by
  let F := fun p => g.inner p (D.gradient f p) (B p)
  have hG := (D.contMDiffAt_gradient (P.potential (S.incl x))).mdifferentiableAt (by simp)
  have hF : MDifferentiableAt I₀ 𝓘(ℝ, ℝ) F (S.incl x) := diff_inner hG hB
  have he : (fun _ => 0) =ᶠ[𝓝 x] F ∘ S.incl := by
    filter_upwards [rW] with y hy
    change 0 = g.inner (S.incl y) (D.gradient f (S.incl y)) (B (S.incl y))
    rw [D.inner_gradient, ← hy, hn]
  have h := S.restrict_deriv hF he w
  let L : (p : X) → TangentSpace I₀ p := fun _ => mfderiv I₁ I₀ S.incl x w
  have hd := D.mvfderiv_inner L hG hB
  unfold LeviCivitaData.covariantDerivativeOnFields at hd
  rw [connection_gradient_eq_zero_of_hasZeroHessian P.potential P.parallel, map_zero,
    zero_apply, zero_add, D.inner_gradient] at hd
  rw [mvfderiv_const,zero_apply] at h
  exact hd.symm.trans h.symm

private theorem inner_derivative
    (hA : MDifferentiableAt I₀ (I₀).tangent (T% A) (S.incl x))
    (hB : MDifferentiableAt I₀ (I₀).tangent (T% B) (S.incl x))
    (rT : S.Related T A x) (rW : S.Related W B x) (rR : S.Related R C x) :
    mvfderiv I₁ (fun y => S.metricZ.inner y (T y) (W y)) x (R x) =
      mvfderiv I₀ (fun p => g.inner p (A p) (B p)) (S.incl x) (C (S.incl x)) := by
  rw [← rR.at_point]
  apply S.restrict_deriv (diff_inner hA hB)
  filter_upwards [rT,rW] with y hy hz
  rw [S.inner,hy,hz]
  rfl

private theorem koszul
    (D' : LeviCivitaData S.metricZ)
    (hT : MDifferentiableAt I₁ (I₁).tangent (T% T) x)
    (hW : MDifferentiableAt I₁ (I₁).tangent (T% W) x)
    (hR : MDifferentiableAt I₁ (I₁).tangent (T% R) x)
    (hA : MDifferentiableAt I₀ (I₀).tangent (T% A) (S.incl x))
    (hB : MDifferentiableAt I₀ (I₀).tangent (T% B) (S.incl x))
    (hC : MDifferentiableAt I₀ (I₀).tangent (T% C) (S.incl x))
    (rT : S.Related T A x) (rW : S.Related W B x) (rR : S.Related R C x) :
    S.metricZ.inner x (D'.connection W x (T x)) (R x) =
      g.inner (S.incl x) (D.connection B (S.incl x) (A (S.incl x))) (C (S.incl x)) := by
  have h := D'.koszul_identity hT hW hR
  rw [S.inner_derivative hB hC rW rR rT,S.inner_derivative hC hA rR rT rW,
    S.inner_derivative hA hB rT rW rR,
    S.inner x (mlieBracket I₁ T W x), S.inner x (mlieBracket I₁ W R x),
    S.inner x (mlieBracket I₁ R T x),
    S.related_bracket hT hW hA hB rT rW,S.related_bracket hW hR hB hC rW rR,
    S.related_bracket hR hT hC hA rR rT,rT.at_point,rW.at_point,rR.at_point,
    ← D.koszul_identity hA hB hC] at h
  exact (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) h)

/-- The ambient derivative of a field tangent along the fiber agrees
with the derivative of its restriction for the induced metric. -/
theorem connection (D' : LeviCivitaData S.metricZ)
    (hW : MDifferentiableAt I₁ (I₁).tangent (T% W) x)
    (hB : MDifferentiableAt I₀ (I₀).tangent (T% B) (S.incl x))
    (rW : S.Related W B x) (w : TangentSpace I₁ x) :
    mfderiv I₁ I₀ S.incl x (D'.connection W x w) =
      D.connection B (S.incl x) (mfderiv I₁ I₀ S.incl x w) := by
  let b := D.connection B (S.incl x) (mfderiv I₁ I₀ S.incl x w)
  have hh := S.horizontal x b (S.normal_derivative S.U S.normal_u hB rW w)
    (S.normal_derivative S.V S.normal_v hB rW w)
  let a : TangentSpace I₁ x := mfderiv I₀ I₁ S.proj (S.incl x) b
  suffices D'.connection W x w = a by rw [this]; exact hh
  apply (S.metricZ.inner_isInvertible x).injective
  apply ContinuousLinearMap.ext
  intro t
  let T := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) w
  let R := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) t
  have hT : ContMDiffAt I₁ (I₁).tangent ∞ (T% T) x := FiberBundle.contMDiffAt_extend I₁ _ _
  have hR : ContMDiffAt I₁ (I₁).tangent ∞ (T% R) x := FiberBundle.contMDiffAt_extend I₁ _ _
  have hk := S.koszul D' (hT.mdifferentiableAt (by simp)) hW (hR.mdifferentiableAt (by simp))
    ((S.smooth_extend hT).mdifferentiableAt (by simp)) hB
    ((S.smooth_extend hR).mdifferentiableAt (by simp))
    (S.related_extend T x) rW (S.related_extend R x)
  simp only [S.extend_incl,T,R,FiberBundle.extend_apply_self] at hk
  rw [hk,S.inner x a,show mfderiv I₁ I₀ S.incl x a = b from hh]

end KahlerRigidity.LinearFactor.Frame
