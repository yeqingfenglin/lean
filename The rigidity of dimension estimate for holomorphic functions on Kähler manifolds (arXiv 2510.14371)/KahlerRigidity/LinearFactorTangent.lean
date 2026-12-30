import KahlerRigidity.LinearFactorDistance
import PoincareLib.Geometry.Riemannian.Curvature.SecondBianchi
import PoincareLib.Geometry.Riemannian.Coordinates.Exponential.JetBounds.ManifoldCurvatureSmooth
/-!
# Tangent spaces of the fiber

The tangents are exactly the simultaneous kernel of the differentials
of the two real potentials. The product gives smooth extensions of
vector fields on the zero section.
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
local notation "IP" => (ModelWithCorners.prod I₁ Iℂ)

theorem incl_mfderiv (x : Z) (v : TangentSpace I₁ x) :
    mfderiv I₁ I₀ S.incl x v = mfderiv IP I₀ S.e (x,0) (v,0) := by
  change mfderiv I₁ I₀ (S.e ∘ fun y => (y,(0:ℂ))) x v = _
  rw [mfderiv_comp (f:=fun y => (y,(0:ℂ))) x (S.smooth.mdifferentiable (by simp) (x,0))
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const), mfderiv_prod_left]
  rfl

/-- Extend a field by keeping its product coordinates constant on the
complex lines. -/
def extend (W : (x : Z) → TangentSpace I₁ x) (p : X) : TangentSpace I₀ p :=
  mfderiv IP I₀ S.e (S.e.symm p) (W (S.proj p),0)

@[simp] theorem extend_incl (W : (x : Z) → TangentSpace I₁ x) (x : Z) :
    S.extend W (S.incl x) = mfderiv I₁ I₀ S.incl x (W x) := by
  rw [S.incl_mfderiv]
  exact congrArg (fun q : Z × ℂ => (mfderiv IP I₀ S.e q (W q.1,0) : EuclideanSpace ℝ (Fin m)))
    (S.e.symm_apply_apply (x,0))

theorem smooth_extend {W : (x : Z) → TangentSpace I₁ x} {x : Z}
    (hW : ContMDiffAt I₁ (I₁).tangent ∞ (T% W) x) :
    ContMDiffAt I₀ (I₀).tangent ∞ (T% (S.extend W)) (S.incl x) := by
  let L := (equivTangentBundleProd I₁ Z Iℂ ℂ).symm
  let H := fun p : X =>
    ((⟨S.proj p, W (S.proj p)⟩ : TangentBundle I₁ Z),
     (⟨S.coordC p,0⟩ : TangentBundle Iℂ ℂ))
  have hH : ContMDiffAt I₀ ((I₁).tangent.prod (Iℂ).tangent) ∞ H (S.incl x) := by
    have hw : ContMDiffAt I₁ (I₁).tangent ∞ (T% W) (S.proj (S.incl x)) := by
      rwa [S.proj_incl]
    have hz : ContMDiff Iℂ (Iℂ).tangent ∞ (fun z : ℂ => (⟨z,0⟩ : TangentBundle Iℂ ℂ)) :=
      fun _ => Bundle.contMDiffAt_zeroSection _ _
    exact (hw.comp _ (S.smooth_proj _)).prodMk ((hz.comp S.smooth_coordC) _)
  have he : (T% (S.extend W)) = tangentMap IP I₀ S.e ∘ L ∘ H := by
    funext y
    obtain ⟨p,rfl⟩ := S.e.surjective y
    let ψ : Z × ℂ → TangentBundle I₀ X := fun q =>
      ⟨S.e p, mfderiv IP I₀ S.e q (W q.1,0)⟩
    let χ : Z × ℂ → TangentBundle I₀ X := fun q =>
      ⟨S.e q, mfderiv IP I₀ S.e q (W q.1,0)⟩
    change ψ (S.e.symm (S.e p)) = χ (S.e.symm (S.e p))
    rw [S.e.symm_apply_apply]
  rw [he]
  exact ((S.smooth.contMDiff_tangentMap (m:=∞) (by simp)).contMDiffAt.comp _
    (contMDiff_equivTangentBundleProd_symm.contMDiffAt.comp _ hH))

theorem proj_mfderiv (x : Z) (v : TangentSpace I₁ x) :
    mfderiv I₀ I₁ S.proj (S.incl x) (mfderiv I₁ I₀ S.incl x v) = v := by
  have h := mfderiv_comp x (S.smooth_proj.mdifferentiable (by simp) (S.incl x))
    (S.smooth_incl.mdifferentiable (by simp) x)
  rw [show S.proj ∘ S.incl = id from funext S.proj_incl,mfderiv_id] at h
  exact (DFunLike.congr_fun h v).symm

theorem normal_u (x : Z) (v : TangentSpace I₁ x) :
    mvfderiv I₀ S.u (S.incl x) (mfderiv I₁ I₀ S.incl x v) = 0 := by
  have h := mvfderiv_comp x (S.U.potential.mdifferentiable (by simp) (S.incl x))
    (S.smooth_incl.mdifferentiable (by simp) x)
  rw [show S.u ∘ S.incl = fun _ => S.u₀ from funext S.u_incl,mvfderiv_const] at h
  exact (DFunLike.congr_fun h v).symm

theorem normal_v (x : Z) (v : TangentSpace I₁ x) :
    mvfderiv I₀ S.v (S.incl x) (mfderiv I₁ I₀ S.incl x v) = 0 := by
  have h := mvfderiv_comp x (S.V.potential.mdifferentiable (by simp) (S.incl x))
    (S.smooth_incl.mdifferentiable (by simp) x)
  rw [show S.v ∘ S.incl = fun _ => S.v₀ from funext S.v_incl,mvfderiv_const] at h
  exact (DFunLike.congr_fun h v).symm

private theorem coordC_part (p : X) (w : TangentSpace I₀ p)
    {a : X → ℝ} (ha : ContMDiff I₀ 𝓘(ℝ, ℝ) ∞ a) (L : ℂ →L[ℝ] ℝ) (t : ℝ)
    (hL : ∀ x z, a (S.e (x,z)) = t + L z) :
    L (mfderiv I₀ Iℂ S.coordC p w) = mvfderiv I₀ a p w := by
  have he : L ∘ S.coordC = a - fun _ => t := by
    funext x
    obtain ⟨⟨y,z⟩,rfl⟩ := S.e.surjective x
    simp [coordC,hL]
  have h := mvfderiv_comp (g:=L) (f:=S.coordC) p
    L.differentiableAt.mdifferentiableAt (S.smooth_coordC.mdifferentiable (by simp) p)
  rw [he,mvfderiv_sub (ha.mdifferentiable (by simp) p) mdifferentiableAt_const,
    mvfderiv_const,sub_zero] at h
  have hl : mvfderiv Iℂ L (S.coordC p) = L := by
    unfold mvfderiv
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  rw [hl] at h
  exact (DFunLike.congr_fun h w).symm

/-- An ambient vector annihilating both real coordinates is tangent
to the zero section. The retraction recovers its intrinsic velocity. -/
theorem horizontal (x : Z) (w : TangentSpace I₀ (S.incl x))
    (hu : mvfderiv I₀ S.u (S.incl x) w = 0) (hv : mvfderiv I₀ S.v (S.incl x) w = 0) :
    mfderiv I₁ I₀ S.incl x (mfderiv I₀ I₁ S.proj (S.incl x) w) = w := by
  have hc : mfderiv I₀ Iℂ S.coordC (S.incl x) w = (0:ℂ) := by
    refine Complex.ext ?_ ?_
    · exact (S.coordC_part _ w S.U.potential Complex.reCLM S.u₀ (fun y z =>
        (S.coord y z).1)).trans hu
    exact (S.coordC_part _ w S.V.potential Complex.imCLM S.v₀ (fun y z =>
      (S.coord y z).2)).trans hv
  have hd := mfderiv_comp (f:=S.e.symm) (g:=S.e) (S.incl x)
    (S.smooth.mdifferentiable (by simp) _) (S.inverse.mdifferentiable (by simp) _)
  rw [show (S.e : Z × ℂ → X) ∘ S.e.symm = id from funext S.e.apply_symm_apply, mfderiv_id] at hd
  have he : mfderiv I₀ IP S.e.symm (S.incl x) w =
      (mfderiv I₀ I₁ S.proj (S.incl x) w, (0:ℂ)) := by
    have h := mfderiv_prodMk (S.smooth_proj.mdifferentiable (by simp) (S.incl x))
      (S.smooth_coordC.mdifferentiable (by simp) (S.incl x))
    exact (DFunLike.congr_fun h w).trans (Prod.ext rfl hc)
  rw [S.incl_mfderiv]
  have hh := (DFunLike.congr_fun hd w).symm
  let L (p : Z × ℂ) (v : EuclideanSpace ℝ (Fin n) × ℂ) : EuclideanSpace ℝ (Fin m) :=
    mfderiv IP I₀ S.e p v
  change L (S.e.symm (S.incl x)) (mfderiv I₀ IP S.e.symm (S.incl x) w) = w at hh
  rw [he,show S.e.symm (S.incl x) = (x,0) from S.e.symm_apply_apply _] at hh
  exact hh

end KahlerRigidity.LinearFactor.Frame
