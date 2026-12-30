import KahlerRigidity.CompactFactorConnection
import PoincareLib.Geometry.Riemannian.Distance.TangentBound

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

open PoincareMT Filter Set Manifold MeasureTheory
open scoped Manifold Bundle Topology ContDiff ENNReal

namespace KahlerRigidity.CompactFactor.ProjectiveLine

open ExampleMetric ExampleMetric.ProductGeometry

variable {m n : ℕ} (c : RealModel n ≃L[ℝ] (Option (Fin m) → ℂ))
    {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ}

local notation "X" => Base m × OnePoint ℂ
local notation "I₀" => 𝓡 n

attribute [-instance] Prod.pseudoMetricSpaceMax Prod.metricSpaceMax

/-- The horizontal component in each real patch. -/
def horizontal : RealModel n →L[ℝ] Base m :=
  (ContinuousLinearMap.snd ℝ ℂ (Base m)).comp (splitCoordinates c).toContinuousLinearMap

theorem horizontal_projection_smooth :
    letI := realAtlas c
    ContMDiff I₀ 𝓘(ℝ, Base m) 1 (Prod.fst : X → Base m) := by
  let _ := realAtlas c
  let _ : IsManifold I₀ ∞ X := realManifold c
  intro x
  have h := contMDiffAt_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := I₀) (n := ∞) x) (mem_chart_source _ _)
  have heq : (Prod.fst : X → Base m) = horizontal c ∘ chartAt (RealModel n) x := by
    funext y
    change y.1 = (splitCoordinates c ((splitCoordinates c).symm (_,y.1))).2
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [heq]
  exact ((horizontal c).contDiff.contDiffAt.contMDiffAt.comp x h).of_le (by simp)

theorem coefficients_diagonal (x u : RealModel n) :
    (ProductGeometry.metric c (-1)).inner x u u =
      factor (-1) (c x none) * ‖c u none‖^2 + ‖horizontal c u‖^2 := by
  change coefficients c (-1) x u u = _
  rw [coefficients_apply, EuclideanSpace.norm_sq_eq]
  simp only [pairing_self]
  rfl

theorem horizontal_projection_bound :
    letI := realAtlas c
    letI := realManifold c
    ∀ (x : X) (v : TangentSpace I₀ x),
      ‖mvfderiv I₀ (Prod.fst : X → Base m) x v‖ ≤ (globalMetric c).tangentNorm x v := by
  let _ := realAtlas c
  let _ : IsManifold I₀ ∞ X := realManifold c
  intro x v
  obtain ⟨e,he,hx⟩ := patch_cover c x
  obtain ⟨p,rfl⟩ : ∃ p, (patch c e).symm p = x := ⟨_,(patch c e).left_inv hx⟩
  obtain ⟨u, rfl⟩ := (patch_invertible c he p).surjective v
  let q := (patch c e).symm
  have hf := (horizontal_projection_smooth c).mdifferentiable one_ne_zero
  have hq := (patch_symm_localDiffeomorph c he).mdifferentiable (by simp)
  have h := mfderiv_comp p (hf (q p)) (hq p)
  change mfderiv I₀ 𝓘(ℝ, Base m) (horizontal c) p = _ at h
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
  have ha : mvfderiv I₀ (Prod.fst : X → Base m) (q p) (mfderiv I₀ I₀ q p u) =
      horizontal c u := (DFunLike.congr_fun h u).symm
  rw [ha]
  change _ ≤ Real.sqrt ((globalMetric c).inner _ _ _)
  erw [← globalMetric_chart c he p u u, coefficients_diagonal]
  nth_rw 1 [← Real.sqrt_sq (norm_nonneg (horizontal c u))]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left
    (mul_nonneg (factor_pos ..).le (sq_nonneg _)))

/-- Projecting to the Euclidean factor decreases intrinsic distances. -/
theorem dist_base_le_intrinsic (x y : X) :
    letI := realAtlas c
    letI := realManifold c
    dist x.1 y.1 ≤ ((globalMetric c).edist x y).toReal := by
  let _ := realAtlas c
  let _ : IsManifold I₀ ∞ X := realManifold c
  let g := globalMetric c
  let _ : Bundle.RiemannianBundle (TangentSpace I₀ : X → Type) := ⟨g.toRiemannianMetric⟩
  have he : edist x.1 y.1 ≤ g.edist x y := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, Base m))]
    change riemannianEDist 𝓘(ℝ, Base m) x.1 y.1 ≤ riemannianEDist I₀ x y
    simp only [riemannianEDist, le_iInf_iff]
    intro γ hγ
    let η : Path x.1 y.1 := γ.map continuous_fst
    have hf := horizontal_projection_smooth c
    have hη : ContMDiff (𝓡∂ 1) 𝓘(ℝ, Base m) 1 η := hf.comp hγ
    refine (biInf_le _ hη).trans ?_
    apply lintegral_mono
    intro t
    change ‖mfderiv (𝓡∂ 1) 𝓘(ℝ, Base m) (Prod.fst ∘ γ) t 1‖ₑ ≤ _
    rw [mfderiv_comp t (hf.mdifferentiable one_ne_zero (γ t)) (hγ.mdifferentiable one_ne_zero t)]
    dsimp only
    rw [← ofReal_norm, ← ofReal_norm, norm_tangentSpace_vectorSpace]
    exact ENNReal.ofReal_le_ofReal
      (horizontal_projection_bound c (γ t) (mfderiv (𝓡∂ 1) I₀ γ t 1))
  exact (show dist x.1 y.1 = (edist x.1 y.1).toReal from dist_edist _ _).trans_le
    (ENNReal.toReal_mono (g.edist_ne_top x y) he)

/-- The preimage of a closed Euclidean ball is a compact cylinder, and
every intrinsic closed ball is closed in such a cylinder. -/
theorem intrinsic_proper :
    letI := realAtlas c
    letI := realManifold c
    letI := (globalMetric c).toMetricSpace
    ProperSpace X := by
  let _ := realAtlas c
  let _ : IsManifold I₀ ∞ X := realManifold c
  let _ := (globalMetric c).toMetricSpace
  constructor
  intro p r
  refine ((isCompact_closedBall p.1 r).prod
      (show IsCompact (univ : Set (OnePoint ℂ)) from isCompact_univ)).of_isClosed_subset Metric.isClosed_closedBall ?_
  intro q hq
  exact ⟨Metric.mem_closedBall.mpr ((dist_base_le_intrinsic c q p).trans
    (Metric.mem_closedBall.mp hq)), mem_univ _⟩

private theorem complete_of_proper {Y : Type*} [MetricSpace Y] [ProperSpace Y] :
    CompleteSpace Y := inferInstance

theorem intrinsic_complete :
    letI := realAtlas c
    letI := realManifold c
    MetricComplete (globalMetric c) := by
  let _ := realAtlas c
  let _ : IsManifold I₀ ∞ X := realManifold c
  exact @complete_of_proper X (globalMetric c).toMetricSpace (intrinsic_proper c)

/-- Passing from a stereographic patch to the whole space can only
decrease distances. -/
theorem patch_intrinsic_le (he : e ∈ atlas ℂ (OnePoint ℂ)) (x y : RealModel n) :
    letI := realAtlas c
    letI := realManifold c
    ((globalMetric c).edist ((patch c e).symm x) ((patch c e).symm y)).toReal ≤
      pathDist (-1) (splitCoordinates c x) (splitCoordinates c y) := by
  let _ := realAtlas c
  let _ : IsManifold I₀ ∞ X := realManifold c
  have h := (ProductGeometry.metric c (-1)).edist_le_mul_of_inner_mfderiv_le
    (globalMetric c) ((patch_symm_localDiffeomorph c he).contMDiff.of_le (by simp))
    zero_lt_one (fun p v => by rw [one_pow, one_mul, globalMetric_chart c he]) x y
  rw [ENNReal.ofReal_one, one_mul, edist_eq_pathDist] at h
  exact ENNReal.toReal_le_of_le_ofReal (pathDist_nonneg ..) h

/-- Every horizontal slice is an isometric copy of Euclidean space. -/
theorem horizontal_isometry (x y : Base m) (q : OnePoint ℂ) :
    letI := realAtlas c
    letI := realManifold c
    ((globalMetric c).edist (x,q) (y,q)).toReal = dist x y := by
  let _ := realAtlas c
  let _ : IsManifold I₀ ∞ X := realManifold c
  refine le_antisymm ?_ (dist_base_le_intrinsic c (x,q) (y,q))
  let e := chartAt ℂ q
  have he := chart_mem_atlas ℂ q
  have h := patch_intrinsic_le c he ((splitCoordinates c).symm (e q,x))
    ((splitCoordinates c).symm (e q,y))
  change ((globalMetric c).edist ((patch c e).symm (patch c e (x,q)))
    ((patch c e).symm (patch c e (y,q)))).toReal ≤ _ at h
  rw [(patch c e).left_inv ((patch_source c _).mpr (mem_chart_source _ _)),
    (patch c e).left_inv ((patch_source c _).mpr (mem_chart_source _ _)),
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at h
  let v := fun t : ℝ => x + t • (y-x)
  have hv : ContDiff ℝ 1 v := by unfold v; fun_prop
  have hw : Walk (-1) (e q,x) (e q,y) (ExampleMetric.length (-1) (fun _ => e q) v) := by
    simpa [v] using Walk.arc (lam := -1) (fun _ => e q) v contDiff_const hv
  refine (h.trans hw.dist_le).trans_eq ?_
  have hd (t : ℝ) : deriv v t = y-x := by
    simpa [v] using (((hasDerivAt_id' t).smul_const (y-x)).const_add x).deriv
  simp [ExampleMetric.length, speed, hd, Real.sqrt_sq (norm_nonneg _), dist_eq_norm, norm_sub_rev]

end KahlerRigidity.CompactFactor.ProjectiveLine
