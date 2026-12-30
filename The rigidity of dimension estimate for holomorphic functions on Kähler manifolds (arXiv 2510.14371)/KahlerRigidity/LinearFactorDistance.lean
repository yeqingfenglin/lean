import KahlerRigidity.LinearFactorProduct
import PoincareLib.Geometry.Riemannian.Distance.TangentBound
import PoincareLib.Geometry.Riemannian.Metric.Induced.Complete

/-!
# Induced metric, distance and completeness of the fiber

Flowing each point back to a fixed level removes the square of its
normal velocity. Both retractions therefore contract intrinsic distance.
Their composition proves the reverse inequality to the immersion bound.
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

section Retraction

variable {f : X → ℝ} (T : ParallelTranslation D f)

/-- The metric of the time-dependent flow on a single vector. -/
private theorem flow_norm (t : ℝ) (x : X) (a : ℝ) (v : TangentSpace I₀ x) :
    let F := fun z : ℝ × X => T.flow z.1 z.2
    let w := mfderiv (𝓘(ℝ, ℝ).prod I₀) I₀ F (t,x) (a,v)
    g.inner (T.flow t x) w w =
      g.inner x v v + 2 * a * mvfderiv I₀ f x v + a^2 := by
  intro F w
  let A := mfderiv I₀ I₀ (T.flow t) x
  let U := D.gradient f (T.flow t x)
  have hw : w = a • U + A v := by
    unfold w
    rw [mfderiv_prod_eq_add_apply (T.smooth.mdifferentiable (by simp) (t,x))]
    have ht := (T.curve x t).mfderiv
    change mfderiv 𝓘(ℝ, ℝ) I₀ (fun s => T.flow s x) t =
      (1 : ℝ →L[ℝ] ℝ).smulRight U at ht
    change mfderiv 𝓘(ℝ, ℝ) I₀ (fun s => T.flow s x) t a + A v = _
    rw [ht]
    rfl
  have hv : g.inner (T.flow t x) (A v) (A v) = g.inner x v v :=
    gradientFlow_preserves_metric T.potential T.parallel T.smooth T.curve T.zero t x v v
  have hc : g.inner (T.flow t x) U (A v) = mvfderiv I₀ f x v := by
    have hs : ContMDiff I₀ I₀ ∞ (T.flow t) :=
      T.smooth.comp (contMDiff_const.prodMk contMDiff_id)
    have he : f ∘ T.flow t = fun y => f y + t := funext (T.time t)
    have h := mvfderiv_comp x ((T.potential _).mdifferentiableAt (by simp))
      ((hs _).mdifferentiableAt (by simp))
    rw [he] at h
    have hh : mvfderiv I₀ (fun y => f y + t) x = mvfderiv I₀ f x := by
      change mvfderiv I₀ (f + fun _ => t) x = _
      rw [mvfderiv_add ((T.potential x).mdifferentiableAt (by simp))
        (mdifferentiableAt_const (c := t)), mvfderiv_const, add_zero]
    rw [hh] at h
    unfold U
    rw [D.inner_gradient]
    exact (congrArg (fun L => L v) h).symm
  rw [hw]
  simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul]
  rw [hv, g.symm (T.flow t x) (A v) U, hc, show g.inner (T.flow t x) U U = 1 from T.unit _]
  ring


private def reset (b : ℝ) (x : X) := T.flow (b - f x) x

private theorem smooth_reset (b : ℝ) : ContMDiff I₀ I₀ ∞ (reset T b) :=
  T.smooth.comp ((contMDiff_const.sub T.potential).prodMk contMDiff_id)

private theorem reset_inner (b : ℝ) (x : X) (v : TangentSpace I₀ x) :
    let w := mfderiv I₀ I₀ (reset T b) x v
    g.inner (reset T b x) w w ≤ g.inner x v v := by
  let t := fun y => b - f y
  let F := fun z : ℝ × X => T.flow z.1 z.2
  have ht : MDifferentiableAt I₀ 𝓘(ℝ, ℝ) t x :=
    mdifferentiableAt_const.sub (T.potential.mdifferentiable (by simp) _)
  have hd : mvfderiv I₀ t x = -mvfderiv I₀ f x := by
    change mvfderiv I₀ ((fun _ => b) - f) x = _
    rw [mvfderiv_sub mdifferentiableAt_const (T.potential.mdifferentiable (by simp) _),
      mvfderiv_const,zero_sub]
  have he : mfderiv I₀ I₀ (reset T b) x v =
      mfderiv (𝓘(ℝ,ℝ).prod I₀) I₀ F (t x,x) (-mvfderiv I₀ f x v,v) := by
    change mfderiv I₀ I₀ (F ∘ fun y => (t y,id y)) x v = _
    rw [mfderiv_comp (f:=fun y => (t y,id y)) (g:=F) x (T.smooth.mdifferentiable (by simp) (t x,x))
      (ht.prodMk mdifferentiableAt_id), mfderiv_prodMk ht mdifferentiableAt_id, mfderiv_id]
    exact congrArg (fun u => mfderiv (𝓘(ℝ,ℝ).prod I₀) I₀ F (t x,x) (u,v))
      (DFunLike.congr_fun hd v)
  dsimp only
  rw [he]
  have h := flow_norm T (t x) x (-mvfderiv I₀ f x v) v
  dsimp only at h
  refine le_trans (le_of_eq h) ?_
  nlinarith [sq_nonneg (mvfderiv I₀ f x v)]

end Retraction

theorem projection_eq :
    S.incl ∘ S.proj = reset S.U S.u₀ ∘ reset S.V S.v₀ := by
  funext p
  obtain ⟨⟨x,z⟩,rfl⟩ := S.e.surjective p
  have h : reset S.V S.v₀ (S.e (x,z)) = S.U.flow z.re (S.incl x) := by
    unfold reset
    rw [(S.coord x z).2, S.flow x z]
    unfold ParallelTranslation.action
    rw [← S.V.add,show S.v₀ - (S.v₀ + z.im) + z.im = 0 by ring,S.V.zero]
    rfl
  simp only [Function.comp_apply,proj,S.e.symm_apply_apply,h]
  unfold reset
  rw [S.U.time,S.u_incl,← S.U.add,show S.u₀ - (S.u₀ + z.re) + z.re = 0 by ring,S.U.zero]

/-- The Riemannian metric on the residual manifold. -/
def metricZ : RiemannianMetric n Z :=
  Induced.pullbackMetric g S.incl S.smooth_incl S.inj

theorem inner (x : Z) (v w : TangentSpace I₁ x) :
    S.metricZ.inner x v w = g.inner (S.incl x)
      (mfderiv I₁ I₀ S.incl x v) (mfderiv I₁ I₀ S.incl x w) := rfl

theorem projection_inner (x : X) (v : TangentSpace I₀ x) :
    let w := mfderiv I₀ I₁ S.proj x v
    S.metricZ.inner (S.proj x) w w ≤ g.inner x v v := by
  let A := reset S.U S.u₀
  let B := reset S.V S.v₀
  have hi : g.inner ((A ∘ B) x) (mfderiv I₀ I₀ (A ∘ B) x v) (mfderiv I₀ I₀ (A ∘ B) x v)
      ≤ g.inner x v v := by
    rw [mfderiv_comp x ((smooth_reset S.U S.u₀).mdifferentiable (by simp) (B x))
      ((smooth_reset S.V S.v₀).mdifferentiable (by simp) x)]
    exact (reset_inner S.U S.u₀ (B x) (mfderiv I₀ I₀ B x v)).trans (reset_inner S.V S.v₀ x v)
  rw [show A ∘ B = S.incl ∘ S.proj from S.projection_eq.symm,
    mfderiv_comp x (S.smooth_incl.mdifferentiable (by simp) (S.proj x))
      (S.smooth_proj.mdifferentiable (by simp) x)] at hi
  exact hi

theorem edist_eq (x y : Z) : S.metricZ.edist x y = g.edist (S.incl x) (S.incl y) := by
  refine le_antisymm ?_ (edist_map_le_of_metric_pullback _ _ S.smooth_incl S.inner x y)
  have h := edist_le_mul_of_inner_mfderiv_le g S.metricZ (S.smooth_proj.of_le (by simp))
    one_pos (fun x v => by simpa using S.projection_inner x v) (S.incl x) (S.incl y)
  simpa using h

theorem intrinsic (hd : ∀ x y, dist x y = (g.edist x y).toReal) (x y : Z) :
    dist x y = (S.metricZ.edist x y).toReal := by
  rw [S.edist_eq, ← hd, S.isometry.dist_eq]

theorem complete [CompleteSpace Z] (hc : MetricComplete g) : MetricComplete S.metricZ :=
  metricComplete_of_isClosedEmbedding _ _ S.smooth_incl S.isometry.isClosedEmbedding S.inner hc

end KahlerRigidity.LinearFactor.Frame
