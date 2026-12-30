import Applications.GrowthRank
import KahlerRigidity.ExampleConnectionSharpness

/-!
# The two largest possible dimensions in Section 1.1

Realize the Euclidean metric using the endpoint parameter of the
product family. The chosen coordinates are real orthonormal before
switching from the Euclidean norm to the complex coordinate chart.
The comparison theorem and Proposition 5.1 then identify the two
largest elements of the set of attained dimensions.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 120000

open PoincareMT
open scoped Manifold Bundle Topology ContDiff ENNReal InnerProductSpace

namespace KahlerRigidity

namespace ExampleMetric.ProductGeometry

variable {n : ℕ} {σ : Type} [Fintype σ]

/-- Coordinates for which the endpoint product metric is exactly the
ordinary Euclidean inner product. -/
theorem orthonormal_coordinates (σ : Type) [Fintype σ] :
    ∃ e : RealModel (2*(Fintype.card σ+1)) ≃L[ℝ] (Option σ → ℂ),
      ∀ x u, coefficients e 1 x u u = ‖u‖ ^ 2 := by
  let Z := EuclideanSpace ℂ (Option σ)
  let Y := RealModel (2*(Fintype.card σ+1))
  have h : Module.finrank ℝ Y = Module.finrank ℝ Z := by
    rw [← Module.finrank_mul_finrank ℝ ℂ Z]
    simp [Y,Z,RealModel,finrank_euclideanSpace,Complex.finrank_real_complex]
  let L := (stdOrthonormalBasis ℝ Y).equiv (stdOrthonormalBasis ℝ Z) (finCongr h)
  let e := L.toContinuousLinearEquiv.trans (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Option σ => ℂ))
  refine ⟨e,fun x u => ?_⟩
  rw [coefficients_sq,← L.norm_map u,EuclideanSpace.norm_sq_eq]
  unfold productNormSq
  apply Finset.sum_congr rfl
  intro i _
  have h1 (a b : ℝ) : productCoefficients 1 i a b = 1 := by
    cases i <;> simp [productCoefficients,coefficient]
  rw [h1,one_mul]
  rfl

variable (e : RealModel n ≃L[ℝ] (Option σ → ℂ))
    (he : ∀ x u, coefficients e 1 x u u = ‖u‖ ^ 2)

include he

private theorem endpoint_metric :
    (metric e 1).toRiemannianMetric =
      (riemannianMetricVectorSpace (RealModel n)).toRiemannianMetric := by
  have pair (x u v : RealModel n) : coefficients e 1 x u v = inner ℝ u v := by
    have h := he x (u+v)
    rw [← real_inner_self_eq_norm_sq] at h
    simp only [map_add,add_apply,inner_add_left,inner_add_right,real_inner_comm u v,
      coefficients_symm e 1 x v u,he,real_inner_self_eq_norm_sq] at h
    linarith
  suffices h : ∀ a b : Bundle.RiemannianMetric
      (TangentSpace (𝓡 n) : RealModel n → Type), a.inner = b.inner → a = b by
    apply h
    funext x
    ext u v
    exact pair x u v
  rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ h
  exact (Bundle.RiemannianMetric.mk.injEq ..).mpr h

theorem endpoint_distance (x y : RealModel n) : (metric e 1).edist x y = edist x y := by
  unfold RiemannianMetric.edist
  rw [endpoint_metric e he]
  exact (IsRiemannianManifold.out (I := 𝓡 n) x y).symm

theorem endpoint_complete : MetricComplete (metric e 1) := by
  have h : (metric e 1).toMetricSpace = (inferInstance : MetricSpace (RealModel n)) := by
    apply MetricSpace.ext
    ext x y
    rw [(metric e 1).toMetricSpace_dist,endpoint_distance e he,edist_dist,
      ENNReal.toReal_ofReal dist_nonneg]
  change @CompleteSpace _ (metric e 1).toMetricSpace.toUniformSpace
  rw [h]
  infer_instance

omit he

theorem endpoint_bisectional :
    (complexStructure e 1 (connection e 1)).NonnegativeBisectional := by
  intro x u v
  change 0 ≤ (connection e 1).curvatureTensor x u (rotation e u) v (rotation e v)
  rw [bisectional_eq,productBisectional_eq,lineCurvature_eq]
  simp

/-- The global linear chart identifies all of the growth spaces,
at the same time and for every choice of center. -/
theorem endpoint_dimension (p : RealModel n) (d : ℕ) :
    letI := complexAtlas e
    Module.finrank ℂ (O (Fintype.card σ+1) p d) = N₁ (Fintype.card σ+1) d := by
  let _ := complexAtlas e
  let A := holomorphicAlgebra (Fintype.card σ+1) (X := RealModel n)
  have ha (f) : f ∈ A ↔ Differentiable ℂ (f ∘ e.symm.toEquiv) := by
    constructor
    · intro hf
      have hh : MDifferentiable 𝓘(ℂ, Fin (Fintype.card σ+1) → ℂ) 𝓘(ℂ,ℂ) f := hf
      exact mdifferentiable_iff_differentiable.mp (hh.comp (chart_inverse e))
    intro hf
    have hh := (mdifferentiable_iff_differentiable.mpr hf).comp (chart_forward e)
    change MDifferentiable _ _ f
    have heq : f ∘ e.symm.toEquiv ∘ e = f := by
      funext y
      exact congrArg f (e.symm_apply_apply y)
    rw [← heq]
    exact hh
  have h := (polynomialEquiv A e.symm.toEquiv e.symm.lipschitz e.lipschitz ha d).finrank_eq
  rw [finrank_degree_le,Fintype.card_option] at h
  rw [O,CheegerColding.growthSpace_center_eq _ p (e.symm.toEquiv 0)]
  exact h.symm

/-- One complete flat Kähler metric realizes the upper bound for all
integer orders. The Riemannian distance agrees with the original metric. -/
theorem maximal_attainment {m : ℕ} (hm : 1 ≤ m) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : ConnectedSpace X)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (2*m))) X) (_ : IsManifold (𝓡 (2*m)) ∞ X)
      (_ : ChartedSpace (Fin m → ℂ) X) (_ : IsManifold 𝓘(ℂ, Fin m → ℂ) 1 X)
      (g : RiemannianMetric (2*m) X) (D : LeviCivitaData g) (K : Liu.ParallelComplexStructure D),
      K.AtlasCompatible m ∧ MetricComplete g ∧ (∀ x y, dist x y = (g.edist x y).toReal) ∧
      K.NonnegativeBisectional ∧
      ∀ p : X, FlatAt m p ∧ ∀ d : ℕ, Module.finrank ℂ (O m p d) = N₁ m d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  obtain ⟨c,hc⟩ := orthonormal_coordinates (Fin k)
  have hconn : ConnectedSpace (RealModel (2*(Fintype.card (Fin k)+1))) := inferInstance
  let _ := complexAtlas c
  let _ := complex_manifold c 1
  let D := connection c 1
  let K := complexStructure c 1 D
  have he (x y) : dist x y = ((metric c 1).edist x y).toReal := by
    rw [endpoint_distance c hc,edist_dist,ENNReal.toReal_ofReal dist_nonneg]
  have hcard : Fintype.card (Fin k) + 1 = k.succ := by rw [Fintype.card_fin]
  rw [← hcard]
  refine ⟨RealModel (2*(Fintype.card (Fin k)+1)),inferInstance,hconn,
    inferInstance,inferInstance,complexAtlas c,complex_manifold c 1,metric c 1,D,K,
    atlas_compatible c 1 D,endpoint_complete c hc,he,endpoint_bisectional c,fun p => ?_⟩
  exact ⟨(K.theorem_1_5 (atlas_compatible c 1 D) rfl (endpoint_complete c hc)
    he (endpoint_bisectional c) (d:=1) le_rfl p).2.mp (endpoint_dimension c p 1),
    endpoint_dimension c p⟩

end ExampleMetric.ProductGeometry

/-- All attained dimensions at the given order in the geometric class
of Theorems 1.5 and 1.6. Include finite dimensionality in the witness. -/
def attainedDimensions (n d : ℕ) : Set ℕ :=
  {k | ∃ (m : ℕ) (X : Type) (_ : MetricSpace X) (_ : ConnectedSpace X)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin m)) X) (_ : IsManifold (𝓡 m) ∞ X)
      (_ : ChartedSpace (Fin n → ℂ) X) (_ : IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X)
      (g : RiemannianMetric m X) (D : LeviCivitaData g) (K : Liu.ParallelComplexStructure D),
      K.AtlasCompatible n ∧ MetricComplete g ∧ (∀ x y, dist x y = (g.edist x y).toReal) ∧
      K.NonnegativeBisectional ∧
      ∃ p : X, FiniteDimensional ℂ (O n p d) ∧ Module.finrank ℂ (O n p d) = k}

variable {n d : ℕ}

theorem first_dimension_attained (hn : 1 ≤ n) (d : ℕ) :
    N₁ n d ∈ attainedDimensions n d := by
  obtain ⟨X,hX,hc,ar,hr,ac,hi,g,D,K,ha,hm,he,hb,hmax⟩ :=
    ExampleMetric.ProductGeometry.maximal_attainment hn
  let p := Classical.choice (inferInstance : Nonempty X)
  exact ⟨2*n,X,hX,hc,ar,hr,ac,hi,g,D,K,ha,hm,he,hb,p,
    (K.orderBound_complete ha hm he hb p).finite d,(hmax p).2 d⟩

theorem second_dimension_attained (hn : 1 ≤ n) (hd : 1 ≤ d) :
    N₂ n d ∈ attainedDimensions n d := by
  obtain ⟨X,hX,hc,_,ar,hr,ac,hi,g,D,K,ha,hm,he,hb,_,_,hmax⟩ :=
    ExampleMetric.ProductGeometry.sharpness hn hd
  let p := Classical.choice (inferInstance : Nonempty X)
  exact ⟨2*n,X,hX,hc,ar,hr,ac,inferInstance,g,D,K,ha,hm,he,hb,p,
    (K.orderBound_complete ha hm he hb p).finite d,(hmax p).1⟩

/-- The maximum and second largest values in Section 1.1. Both are
attained by complete metrics. Removing only the maximum leaves the
second value as an actual maximum of the remaining set. -/
theorem largest_and_second_largest (hn : 1 ≤ n) (hd : 1 ≤ d) :
    IsGreatest (attainedDimensions n d) (N₁ n d) ∧
    IsGreatest (attainedDimensions n d \ {N₁ n d}) (N₂ n d) := by
  refine ⟨⟨first_dimension_attained hn d,?_⟩,
    ⟨⟨second_dimension_attained hn hd,(second_lt_first hn hd).ne⟩,?_⟩⟩
  · rintro _ ⟨_,_,_,_,_,_,_,_,_,_,K,ha,hm,he,hb,p,_,rfl⟩
    exact K.dimension_le_complete ha hm he hb p d
  rintro _ ⟨⟨_,_,_,_,_,_,_,_,_,_,K,ha,hm,he,hb,p,_,rfl⟩,hneq⟩
  by_contra! hlt
  have hflat := (K.theorem_1_6_paper ha hm he hb hn hd (p := p) hlt).2
  exact hneq (hflat.dimension d)

end KahlerRigidity
