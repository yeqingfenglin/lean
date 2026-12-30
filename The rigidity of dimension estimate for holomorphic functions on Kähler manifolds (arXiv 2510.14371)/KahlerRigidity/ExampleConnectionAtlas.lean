import KahlerRigidity.ExampleConnectionDistance
import KahlerRigidity.LiuAtlas
import KahlerRigidity.Dichotomy
import KahlerRigidity.CheegerColding.MovingCenter

/-!
# A compatible atlas and the sharp dimension for the intrinsic metric

Reindex the product coordinates by a finite ordinal. This realizes the
complex atlas used by the rigidity theorems. Pulling back through that
chart identifies the growth space of the intrinsic metric with the
coordinate space already computed in Proposition 5.1(ii).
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

def reindex (σ : Type*) [Fintype σ] :
    (Option σ → ℂ) ≃L[ℂ] (Fin (Fintype.card σ + 1) → ℂ) :=
  ContinuousLinearEquiv.piCongrLeft ℂ (fun _ => ℂ)
    (Fintype.equivFinOfCardEq (Fintype.card_option (α := σ)))

/-- The chart acts on tangent vectors by the same linear map. -/
def finiteChart : RealModel n ≃L[ℝ] (Fin (Fintype.card σ + 1) → ℂ) :=
  e.trans ((reindex σ).toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv

theorem finiteChart_apply (x : RealModel n) :
    finiteChart e x = reindex σ (e x) := rfl

theorem finiteChart_rotation (w : RealModel n) :
    finiteChart e (rotation e w) = Complex.I • finiteChart e w := by
  have h : e (rotation e w) = Complex.I • e w := funext (rotation_apply e w)
  rw [finiteChart_apply,finiteChart_apply,h,map_smul]

@[instance_reducible] def complexAtlas : ChartedSpace (Fin (Fintype.card σ + 1) → ℂ) (RealModel n) :=
  (finiteChart e).toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace rfl

section Charts

local notation "F" => Fin (Fintype.card σ + 1) → ℂ

theorem complex_manifold (k : ℕ∞ω) :
    letI := complexAtlas e
    IsManifold 𝓘(ℂ, F) k (RealModel n) :=
  (finiteChart e).toHomeomorph.toOpenPartialHomeomorph.isManifold_singleton rfl

theorem atlas_compatible (D : LeviCivitaData (metric e lam)) :
    letI := complexAtlas e
    (complexStructure e lam D).AtlasCompatible (Fintype.card σ + 1) := by
  let _ := complexAtlas e
  intro x
  change ContMDiffAt (𝓡 n) 𝓘(ℝ, F) ∞ (finiteChart e) x ∧
    ∀ w, mvfderiv (𝓡 n) (finiteChart e) x (rotation e w) =
      Complex.I • mvfderiv (𝓡 n) (finiteChart e) x w
  refine ⟨(finiteChart e).contDiff.contDiffAt.contMDiffAt,fun w => ?_⟩
  simp only [mvfderiv,mfderiv_eq_fderiv,ContinuousLinearEquiv.fderiv]
  exact finiteChart_rotation e w

theorem chart_forward :
    letI := complexAtlas e
    MDifferentiable 𝓘(ℂ, F) 𝓘(ℂ, Option σ → ℂ) e := by
  let _ := complexAtlas e
  let _ : IsManifold 𝓘(ℂ, F) 1 (RealModel n) := complex_manifold e 1
  have h : MDifferentiable 𝓘(ℂ, F) 𝓘(ℂ, F) (finiteChart e) := by
    intro x
    exact mdifferentiableAt_atlas (I := 𝓘(ℂ, F))
      (e := (finiteChart e).toHomeomorph.toOpenPartialHomeomorph)
      (by exact Set.mem_singleton _) (x := x) (Set.mem_univ _)
  have h' := (mdifferentiable_iff_differentiable.mpr (reindex σ).symm.differentiable).comp h
  simpa only [Function.comp_def,finiteChart_apply,ContinuousLinearEquiv.symm_apply_apply] using h'

theorem chart_inverse :
    letI := complexAtlas e
    MDifferentiable 𝓘(ℂ, Option σ → ℂ) 𝓘(ℂ, F) e.symm := by
  let _ := complexAtlas e
  let _ : IsManifold 𝓘(ℂ, F) 1 (RealModel n) := complex_manifold e 1
  have h : MDifferentiable 𝓘(ℂ, F) 𝓘(ℂ, F) (finiteChart e).symm := by
    intro z
    exact mdifferentiableAt_atlas_symm (I := 𝓘(ℂ, F))
      (e := (finiteChart e).toHomeomorph.toOpenPartialHomeomorph)
      (by exact Set.mem_singleton _) (x := z) (Set.mem_univ _)
  have he : (finiteChart e).symm ∘ (reindex σ) = e.symm := by
    funext z
    apply (finiteChart e).injective
    rw [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply,
      finiteChart_apply,ContinuousLinearEquiv.apply_symm_apply]
  rw [← he]
  exact h.comp (mdifferentiable_iff_differentiable.mpr (reindex σ).differentiable)

end Charts

/-- Distance from the origin in the chart. -/
theorem origin_distance (y : RealModel n) :
    ((metric e lam).edist 0 y).toReal = fromOrigin lam (e y) := by
  rw [edist_eq_pathDist, ENNReal.toReal_ofReal (pathDist_nonneg ..),map_zero]
  rfl

/-- Transfer holomorphicity and growth through the same global chart.
Both the metric and atlas on the source are explicit in this lemma. -/
def growthEquiv {X : Type*} [MetricSpace X] {m : ℕ} [ChartedSpace (Fin m → ℂ) X]
    (p : X) (a : X ≃ (Option σ → ℂ))
    (ha : MDifferentiable 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Option σ → ℂ) a)
    (hb : MDifferentiable 𝓘(ℂ, Option σ → ℂ) 𝓘(ℂ, Fin m → ℂ) a.symm)
    (hr : ∀ y, dist p y = fromOrigin lam (a y)) (d : ℕ) :
    O m p d ≃ₗ[ℂ] metricEntire σ lam d := by
  let L : O m p d →ₗ[ℂ] metricEntire σ lam d := {
    toFun f := ⟨f.val ∘ a.symm, by
      have hf : MDifferentiable 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ℂ) f.val := f.property.1
      refine ⟨mdifferentiable_iff_differentiable.mp (hf.comp hb),?_⟩
      obtain ⟨M,hM,h⟩ := (mem_growthSpace.mp f.property).2
      refine ⟨M,hM,fun z => ?_⟩
      simpa only [Function.comp_apply,hr,a.apply_symm_apply] using h (a.symm z)⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  apply LinearEquiv.ofBijective L
  constructor
  · intro f g h
    apply Subtype.ext
    funext y
    obtain ⟨z,rfl⟩ := a.symm.surjective y
    exact congrFun (congrArg Subtype.val h) z
  · intro f
    obtain ⟨hf,M,hM,h⟩ := f.property
    have h' : f.val ∘ a ∈ O m p d := by
      apply mem_growthSpace.mpr
      refine ⟨(mdifferentiable_iff_differentiable.mpr hf).comp ha,M,hM,fun y => ?_⟩
      rw [Function.comp_apply,hr]
      exact h (a y)
    exact ⟨⟨_,h'⟩,Subtype.ext (funext fun z => congrArg f.val (a.apply_symm_apply z))⟩

/-- Sharpness for the growth space used by the rigidity theorems. -/
theorem intrinsic_dimension {d : ℕ} (hd : 1 ≤ d) (hl : ((d : ℝ)-1)/d < lam)
    (hu : lam < 1) :
    letI := (metric e lam).toMetricSpace
    letI := complexAtlas e
    Module.finrank ℂ (O (Fintype.card σ + 1) (0 : RealModel n) d) =
      N₂ (Fintype.card σ + 1) d := by
  have ha := chart_forward e
  have hb := chart_inverse e
  have hdist := origin_distance e lam
  let _ := (metric e lam).toMetricSpace
  let _ := complexAtlas e
  exact (growthEquiv lam 0 e.toEquiv ha hb hdist d).finrank_eq.trans
    (metric_dimension σ hd hl hu)

/-- The second threshold occurs at every center and prevents a
biholomorphic isometry with the Euclidean space. -/
theorem sharp_at_every_point {d : ℕ} (hd : 1 ≤ d) (hl : ((d : ℝ)-1)/d < lam)
    (hu : lam < 1) :
    letI := (metric e lam).toMetricSpace
    letI := complexAtlas e
    ∀ p : RealModel n,
      Module.finrank ℂ (O (Fintype.card σ + 1) p d) = N₂ (Fintype.card σ + 1) d ∧
      ¬FlatAt (Fintype.card σ + 1) p := by
  have h := intrinsic_dimension e lam hd hl hu
  let _ := (metric e lam).toMetricSpace
  let _ := complexAtlas e
  intro p
  have he : O (Fintype.card σ + 1) p d = O (Fintype.card σ + 1) (0 : RealModel n) d :=
    CheegerColding.growthSpace_center_eq _ _ _ _
  have h' : Module.finrank ℂ (O (Fintype.card σ + 1) p d) = N₂ (Fintype.card σ + 1) d := by
    rw [he]
    exact h
  refine ⟨h', fun hf => ?_⟩
  exact (second_lt_first (n := Fintype.card σ + 1) (by omega) hd).ne (h'.symm.trans (hf.dimension d))

end KahlerRigidity.ExampleMetric.ProductGeometry
