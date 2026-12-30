import KahlerRigidity.ExampleConnection
import KahlerRigidity.ExampleManifold
import PoincareLib.Geometry.Riemannian.Comparison.Volume.Conjugate.Energy.Length
import PoincareLib.Geometry.Riemannian.Compactness.IntrinsicMetric

/-!
# The intrinsic distance of the metric in Proposition 5.1

Compare a smooth arc in the real chart with its two projections.
The Riemannian speed agrees with the one used for the piecewise
length distance. Arbitrarily good regular competitors and the triangle
inequality then identify the distances. Completeness follows from
the complete length model of the example.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

open PoincareMT
open scoped Manifold Bundle Topology ContDiff ENNReal

namespace KahlerRigidity.ExampleMetric.ProductGeometry

variable {n : ℕ} {σ : Type*} [Fintype σ]
    (e : RealModel n ≃L[ℝ] (Option σ → ℂ)) (lam : ℝ)

/-- Separate the conformal line and use the Euclidean norm on the tail. -/
def splitCoordinates : RealModel n ≃L[ℝ] ℂ × EuclideanSpace ℂ σ :=
  let S : (Option σ → ℂ) ≃ₗ[ℝ] ℂ × EuclideanSpace ℂ σ := {
    toFun := fun z => (z none,WithLp.toLp 2 (fun i => z (some i)))
    invFun := fun p i => i.elim p.1 (fun j => p.2 j)
    left_inv := fun z => funext fun i => by cases i <;> rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  (e.toLinearEquiv.trans S).toContinuousLinearEquiv

theorem splitCoordinates_symm (u : ℂ) (v : EuclideanSpace ℂ σ) :
    e ((splitCoordinates e).symm (u,v)) = fun i => i.elim u (fun j => v j) := by
  change e (e.symm _) = _
  rw [e.apply_symm_apply]
  rfl

variable {u : ℝ → ℂ} {v : ℝ → EuclideanSpace ℂ σ}

def arc (u : ℝ → ℂ) (v : ℝ → EuclideanSpace ℂ σ) (t : ℝ) :=
  (splitCoordinates e).symm (u t,v t)

theorem arc_smooth (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    ContDiff ℝ 1 (arc e u v) :=
  (splitCoordinates e).symm.contDiff.comp (hu.prodMk hv)

theorem arc_deriv (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (t : ℝ) :
    deriv (arc e u v) t = (splitCoordinates e).symm (deriv u t,deriv v t) := by
  have h := (hu.differentiable one_ne_zero t).hasDerivAt.prodMk
    (hv.differentiable one_ne_zero t).hasDerivAt
  exact ((splitCoordinates e).symm.hasFDerivAt.comp_hasDerivAt t h).deriv

theorem arc_speed (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    (fun t => (metric e lam).tangentNorm (arc e u v t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (arc e u v) t 1)) = speed lam u v := by
  funext t
  rw [mfderiv_eq_fderiv]
  change Real.sqrt (coefficients e lam (arc e u v t)
    (deriv (arc e u v) t) (deriv (arc e u v) t)) = _
  rw [coefficients_sq,arc_deriv e hu hv,arc,splitCoordinates_symm,splitCoordinates_symm,
    ← speed_sq,Real.sqrt_sq (by exact Real.sqrt_nonneg _)]

theorem arc_length (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    (metric e lam).pathELength (arc e u v) 0 1 = ENNReal.ofReal (length lam u v) := by
  have h := arc_speed e lam hu hv
  have hc := (speed_continuous lam hu hv).continuousOn (s := Set.Icc 0 1)
  rw [← h] at hc
  rw [RiemannianMetric.pathELength_eq_ofReal_integral_speed _ zero_le_one hc]
  exact congrArg (fun f : ℝ → ℝ => ENNReal.ofReal (∫ t in (0:ℝ)..1, f t)) h

/-- Each oriented arc bounds the intrinsic distance. Applying the
triangle inequality handles arbitrary finite subdivisions. -/
theorem walk_bound {p q : ℂ × EuclideanSpace ℂ σ} {l : ℝ} (h : Walk lam p q l) :
    (metric e lam).edist ((splitCoordinates e).symm p) ((splitCoordinates e).symm q) ≤
      ENNReal.ofReal l := by
  let _ : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : RealModel n → Type) :=
    ⟨(metric e lam).toRiemannianMetric⟩
  induction h with
  | arc u v hu hv =>
    rw [← arc_length e lam hu hv]
    exact Manifold.riemannianEDist_le_pathELength
      (arc_smooth e hu hv).contMDiff.contMDiffOn rfl rfl zero_le_one
  | reverse _ ih =>
    exact (Manifold.riemannianEDist_comm (I := 𝓡 n) (M := RealModel n)).trans_le ih
  | join P Q ih jh =>
    rw [ENNReal.ofReal_add P.nonneg Q.nonneg]
    exact (Manifold.riemannianEDist_triangle (I := 𝓡 n) (M := RealModel n)).trans (add_le_add ih jh)

theorem edist_le_pathDist (x y : RealModel n) :
    ((metric e lam).edist x y).toReal ≤ pathDist lam (splitCoordinates e x)
      (splitCoordinates e y) := by
  apply le_pathDist
  intro l h
  have he := walk_bound e lam h
  rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply] at he
  exact ENNReal.toReal_le_of_le_ofReal h.nonneg he

/-- In the reverse direction the competitors for the Riemannian
distance can be chosen globally C¹ and stationary near the endpoints. -/
theorem pathDist_le_edist (x y : RealModel n) :
    ENNReal.ofReal (pathDist lam (splitCoordinates e x) (splitCoordinates e y)) ≤
      (metric e lam).edist x y := by
  let _ : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : RealModel n → Type) :=
    ⟨(metric e lam).toRiemannianMetric⟩
  by_contra! h
  obtain ⟨γ,h₀,h₁,hγ,hlen,_,_⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt (I := 𝓡 n) h zero_lt_one
  have hc : ContDiff ℝ 1 γ := contMDiff_iff_contDiff.mp hγ
  have hs := (splitCoordinates e).contDiff.comp hc
  let u := fun t => (splitCoordinates e (γ t)).1
  let v := fun t => (splitCoordinates e (γ t)).2
  have hu : ContDiff ℝ 1 u := hs.fst
  have hv : ContDiff ℝ 1 v := hs.snd
  have he : arc e u v = γ := funext fun t => (splitCoordinates e).symm_apply_apply (γ t)
  have hwalk : Walk lam (splitCoordinates e x) (splitCoordinates e y) (length lam u v) := by
    rw [← h₀,← h₁]
    exact Walk.arc u v hu hv
  apply hlen.not_ge
  have hl := arc_length e lam hu hv
  rw [he] at hl
  exact (ENNReal.ofReal_le_ofReal hwalk.dist_le).trans_eq hl.symm

theorem edist_eq_pathDist (x y : RealModel n) :
    (metric e lam).edist x y =
      ENNReal.ofReal (pathDist lam (splitCoordinates e x) (splitCoordinates e y)) :=
  le_antisymm ((ENNReal.le_ofReal_iff_toReal_le ((metric e lam).edist_ne_top x y)
    (pathDist_nonneg ..)).mpr (edist_le_pathDist e lam x y)) (pathDist_le_edist e lam x y)

variable [Fact (0 < lam)] [Fact (lam < 1)]

def toModel : RealModel n ≃ Model σ lam where
  toFun x := ⟨splitCoordinates e x⟩
  invFun z := (splitCoordinates e).symm z.coords
  left_inv := (splitCoordinates e).symm_apply_apply
  right_inv z := Space.ext ((splitCoordinates e).apply_symm_apply z.coords)

theorem model_dist (x y : RealModel n) :
    dist (toModel e lam x) (toModel e lam y) = ((metric e lam).edist x y).toReal := by
  rw [edist_eq_pathDist, ENNReal.toReal_ofReal (pathDist_nonneg ..)]
  rfl

/-- This is the same complete metric model as in the dimension computation. -/
def modelIsometry :
    @IsometryEquiv (RealModel n) (Model σ lam)
      (@PseudoMetricSpace.toPseudoEMetricSpace _
        (metric e lam).toMetricSpace.toPseudoMetricSpace) _ := by
  let _ : PseudoEMetricSpace (RealModel n) :=
    @PseudoMetricSpace.toPseudoEMetricSpace _ (metric e lam).toMetricSpace.toPseudoMetricSpace
  refine ⟨toModel e lam,?_⟩
  intro x y
  change edist (toModel e lam x) (toModel e lam y) = (metric e lam).edist x y
  rw [edist_dist, model_dist, ENNReal.ofReal_toReal ((metric e lam).edist_ne_top x y)]

theorem metric_complete : MetricComplete (metric e lam) := by
  let _ : PseudoEMetricSpace (RealModel n) :=
    @PseudoMetricSpace.toPseudoEMetricSpace _ (metric e lam).toMetricSpace.toPseudoMetricSpace
  exact (modelIsometry e lam).completeSpace

end KahlerRigidity.ExampleMetric.ProductGeometry
