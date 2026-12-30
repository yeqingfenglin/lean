import KahlerRigidity.CompactFactorProjectiveLine
import KahlerRigidity.ExampleConnectionAtlas
import PoincareLib.Geometry.Riemannian.Metric.Gluing.Descent
import PoincareLib.Geometry.Riemannian.Connection.Construction
import PoincareLib.Geometry.Riemannian.Curvature.LocalIsometry
import PoincareLib.Geometry.Riemannian.Connection.Pullback

/-!
# Levi-Civita curvature of the compact-factor sharpness example

Both inverse stereographic charts identify the projective product locally
with the λ = -1 metric of `ProductGeometry`. The two inner products agree
under the actual differential of each coordinate change. Metric descent
produces a smooth global Riemannian metric. Its Levi-Civita connection
preserves the chart rotations. Its bisectional curvature is nonnegative,
and the complex atlas agrees with the one used in the growth-space proof.

The metric comparison here is infinitesimal. Identifying the global
intrinsic length distance and the Riemannian volume measure with the
explicit distance and measure in `CompactFactorProjectiveLine` would
require additional distance and integration arguments.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

open PoincareMT Filter Set
open scoped Manifold Bundle Topology ContDiff

namespace KahlerRigidity.CompactFactor.ProjectiveLine

open ExampleMetric ExampleMetric.ProductGeometry

variable {m n : ℕ} (c : RealModel n ≃L[ℝ] (Option (Fin m) → ℂ))
    {e e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ}

/-- Put the distinguished conformal coordinate last, as in the global product. -/
def complexSplit (m : ℕ) : (Option (Fin m) → ℂ) ≃L[ℂ] Base m × ℂ :=
  let S : (Option (Fin m) → ℂ) ≃ₗ[ℂ] Base m × ℂ := {
    toFun := fun z => (WithLp.toLp 2 (fun i => z (Option.some i)), z none)
    invFun := fun p i => i.elim p.2 (fun j => p.1 j)
    left_inv := fun z => funext fun i => by cases i <;> rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  S.toContinuousLinearEquiv

/-- Coordinates for the real metric and its Levi-Civita connection. -/
def patch (e : OpenPartialHomeomorph (OnePoint ℂ) ℂ) :
    OpenPartialHomeomorph (Base m × OnePoint ℂ) (RealModel n) :=
  ((OpenPartialHomeomorph.refl (Base m)).prod e).trans
    (((splitCoordinates c).trans
      (ContinuousLinearEquiv.prodComm ℝ ℂ (Base m))).symm.toHomeomorph.toOpenPartialHomeomorph)

theorem patch_source (x : Base m × OnePoint ℂ) :
    x ∈ (patch c e).source ↔ x.2 ∈ e.source :=
  ⟨fun h => h.1.2, fun h => ⟨⟨mem_univ _,h⟩, mem_univ _⟩⟩

theorem target_univ (he : e ∈ atlas ℂ (OnePoint ℂ)) (z : ℂ) : z ∈ e.target := by
  change e = affine ∨ e = polar at he
  rcases he with rfl | rfl
  · exact mem_univ _
  · exact ⟨mem_univ _, mem_univ _⟩

theorem patch_target (he : e ∈ atlas ℂ (OnePoint ℂ)) (x : RealModel n) :
    x ∈ (patch c e).target :=
  ⟨mem_univ _, ⟨mem_univ _, target_univ he _⟩⟩

theorem patch_cover (x : Base m × OnePoint ℂ) :
    ∃ e ∈ atlas ℂ (OnePoint ℂ), x ∈ (patch c e).source :=
  ⟨_, chart_mem_atlas ℂ x.2, (patch_source c x).mpr (mem_chart_source _ x.2)⟩

theorem patch_apply (e : OpenPartialHomeomorph (OnePoint ℂ) ℂ) (x : Base m × OnePoint ℂ) :
    patch c e x = (splitCoordinates c).symm (e x.2, x.1) := rfl

theorem patch_symm_apply (e : OpenPartialHomeomorph (OnePoint ℂ) ℂ) (x : RealModel n) :
    (patch c e).symm x = ((splitCoordinates c x).2, e.symm (splitCoordinates c x).1) := rfl

section Differential

attribute [-instance] Prod.pseudoMetricSpaceMax Prod.metricSpaceMax

/-- The distance on the compactified product induces precisely the quadratic
form of the local Levi-Civita metric, in either projective chart. -/
theorem patch_metric_differential (he : e ∈ atlas ℂ (OnePoint ℂ)) (x u : RealModel n) :
    letI := productMetric (Base m) (OnePoint ℂ)
    Tendsto (fun t : ℝ =>
      dist ((patch c e).symm x) ((patch c e).symm (x + t • u)) ^ 2 / t^2)
      (𝓝[≠] 0) (𝓝 ((ProductGeometry.metric c (-1)).inner x u u)) := by
  let _ := productMetric (Base m) (OnePoint ℂ)
  change Tendsto _ _ (𝓝 (coefficients c (-1) x u u))
  rw [coefficients_sq]
  simp only [patch_symm_apply, map_add, map_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd]
  have h (w : RealModel n) : (fun i : Option (Fin m) =>
      i.elim (splitCoordinates c w).1 (fun j => (splitCoordinates c w).2 j)) = c w := by
    funext i
    cases i <;> rfl
  have ht := product_metric_derivative_sq he (splitCoordinates c x).2 (splitCoordinates c u).2
    (splitCoordinates c x).1 (splitCoordinates c u).1
  rw [h, h] at ht
  exact ht

end Differential

/-- With the real curvature convention the line has sectional curvature four.
Only the projective component contributes to the bisectional numerator. -/
theorem patch_bisectional (D : LeviCivitaData (ProductGeometry.metric c (-1)))
    (x u v : RealModel n) :
    D.curvatureTensor x u (rotation c u) v (rotation c v) =
      4 * (factor (-1) (c x none) * ‖c u none‖^2) *
          (factor (-1) (c x none) * ‖c v none‖^2) := by
  rw [bisectional_eq, productBisectional_eq, lineCurvature_eq, factor,
    coefficient_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [sq]
  ring

section LocalModel

attribute [-instance] Prod.pseudoMetricSpaceMax Prod.metricSpaceMax

/-- The local complex atlas identifies the Levi-Civita parallel rotation
with multiplication by i. The angle metric on the compactified space and
the smooth metric on this chart have the same differential. -/
theorem local_kahler_model (he : e ∈ atlas ℂ (OnePoint ℂ)) :
    let g := ProductGeometry.metric c (-1)
    let D := connection c (-1)
    let K := complexStructure c (-1) D
    letI := complexAtlas c
    letI := productMetric (Base m) (OnePoint ℂ)
    IsManifold 𝓘(ℂ, Fin (Fintype.card (Fin m) + 1) → ℂ) ∞ (RealModel n) ∧
    K.AtlasCompatible (Fintype.card (Fin m) + 1) ∧
    K.NonnegativeBisectional ∧
    (∀ x u : RealModel n, Tendsto (fun t : ℝ =>
      dist ((patch c e).symm x) ((patch c e).symm (x + t • u)) ^ 2 / t^2)
        (𝓝[≠] 0) (𝓝 (g.inner x u u))) ∧
    (∀ x u v : RealModel n, D.curvatureTensor x u (K.J x u) v (K.J x v) =
      4 * (factor (-1) (c x none) * ‖c u none‖^2) *
          (factor (-1) (c x none) * ‖c v none‖^2)) :=
  ⟨complex_manifold c ∞, atlas_compatible c (-1) _, product_nonnegative c (-1) (by norm_num),
    patch_metric_differential c he, patch_bisectional c _⟩

end LocalModel

section Holomorphic

local notation "A" => Fin (m+1) → ℂ
local notation "B" => Fin (Fintype.card (Fin m)+1) → ℂ

/-- The corresponding member of the global complex atlas. -/
def patchComplex (m : ℕ) (e : OpenPartialHomeomorph (OnePoint ℂ) ℂ) :
    OpenPartialHomeomorph (Base m × OnePoint ℂ) (Fin (m+1) → ℂ) :=
  ((OpenPartialHomeomorph.refl (Base m)).prod e).trans
    (coordinates m).toHomeomorph.toOpenPartialHomeomorph

theorem patchComplex_mem (m : ℕ) (he : e ∈ atlas ℂ (OnePoint ℂ)) :
    letI := coordinateAtlas m
    patchComplex m e ∈ atlas (Fin (m+1) → ℂ) (Base m × OnePoint ℂ) := by
  refine ⟨(OpenPartialHomeomorph.refl (Base m)).prod e, ?_, rfl⟩
  exact mem_image2_of_mem (show OpenPartialHomeomorph.refl (Base m) ∈
    atlas (Base m) (Base m) from mem_singleton _) he

/-- The inverse patch is holomorphic from the model with its compatible
complex atlas to the compactified product with the global atlas. -/
theorem patch_symm_holomorphic (he : e ∈ atlas ℂ (OnePoint ℂ)) :
    letI := coordinateAtlas m
    letI := complexAtlas c
    MDifferentiable 𝓘(ℂ, B) 𝓘(ℂ, A) (patch c e).symm := by
  let _ := coordinateAtlas m
  let _ := complexAtlas c
  let _ : IsManifold 𝓘(ℂ, A) 1 (Base m × OnePoint ℂ) := coordinateManifold m 1
  let f := (complexSplit m).trans (coordinates m)
  have hf : MDifferentiable 𝓘(ℂ, B) 𝓘(ℂ, A) (f ∘ c) :=
    (mdifferentiable_iff_differentiable.mpr f.differentiable).comp (chart_forward c)
  have hg : MDifferentiable 𝓘(ℂ, A) 𝓘(ℂ, A) (patchComplex m e).symm := by
    intro x
    exact mdifferentiableAt_atlas_symm (I := 𝓘(ℂ, A)) (patchComplex_mem m he)
      ⟨mem_univ _, ⟨mem_univ _, target_univ he _⟩⟩
  have hr : (patchComplex m e).symm ∘ (f ∘ c) = (patch c e).symm := by
    funext x
    change Prod.map id e.symm ((coordinates m).symm
      (coordinates m (complexSplit m (c x)))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [← hr]
  exact hg.comp hf

theorem patch_holomorphic (he : e ∈ atlas ℂ (OnePoint ℂ)) :
    letI := coordinateAtlas m
    letI := complexAtlas c
    ∀ x ∈ (patch c e).source, MDifferentiableAt 𝓘(ℂ, A) 𝓘(ℂ, B) (patch c e) x := by
  let _ := coordinateAtlas m
  let _ := complexAtlas c
  let _ : IsManifold 𝓘(ℂ, A) 1 (Base m × OnePoint ℂ) := coordinateManifold m 1
  let f := (complexSplit m).trans (coordinates m)
  have hf : MDifferentiable 𝓘(ℂ, A) 𝓘(ℂ, B) (c.symm ∘ f.symm) :=
    (chart_inverse c).comp (mdifferentiable_iff_differentiable.mpr f.symm.differentiable)
  have hr : (c.symm ∘ f.symm) ∘ patchComplex m e = patch c e := by
    funext x
    change c.symm ((complexSplit m).symm ((coordinates m).symm
      (coordinates m (x.1,e x.2)))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  intro x hx
  rw [← hr]
  exact (hf _).comp x (mdifferentiableAt_atlas (I := 𝓘(ℂ, A)) (patchComplex_mem m he) hx)

end Holomorphic

section Overlaps

open OpenPartialHomeomorph

/-- Both possible changes of projective coordinates are holomorphic
isometries of the conformal line on their domains. -/
theorem transition_isometry (he : e ∈ atlas ℂ (OnePoint ℂ))
    (he' : e' ∈ atlas ℂ (OnePoint ℂ)) {z : ℂ} (hz : z ∈ (e.symm ≫ₕ e').source) :
    let F := (e.symm ≫ₕ e' : ℂ → ℂ)
    HasDerivAt F (deriv F z) z ∧ ∀ v : ℂ,
      factor (-1) (F z) * ‖deriv F z * v‖^2 = factor (-1) z * ‖v‖^2 := by
  have hU := (e.symm ≫ₕ e').open_source.mem_nhds hz
  rcases transition he he' with h | ⟨hn, h⟩
  · have hid := (hasDerivAt_id z).congr_of_eventuallyEq (h.eventuallyEq_of_mem hU)
    exact ⟨hid.deriv.symm ▸ hid, fun v => by rw [hid.deriv, h hz, id_eq, one_mul]⟩
  · have hi := (hasDerivAt_inv (show z ≠ 0 from hn hz)).congr_of_eventuallyEq
      (h.eventuallyEq_of_mem hU)
    refine ⟨hi.deriv.symm ▸ hi, fun v => ?_⟩
    rw [hi.deriv, h hz, ← (hasDerivAt_inv (show z ≠ 0 from hn hz)).deriv]
    exact reciprocal_isometry (hn hz) v

/-- The transition acts trivially on the flat summand. -/
theorem patch_transition (e e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ) (x : RealModel n) :
    c (((patch c e).symm ≫ₕ patch c e') x) =
      fun i => i.elim ((e.symm ≫ₕ e') (c x none)) (fun j => c x (Option.some j)) := by
  rw [trans_apply, patch_symm_apply, patch_apply, splitCoordinates_symm]
  rfl

theorem patch_transition_source {x : RealModel n}
    (hx : x ∈ ((patch c e).symm ≫ₕ patch c e').source) :
    c x none ∈ (e.symm ≫ₕ e').source := ⟨hx.1.2.2, hx.2.1.2⟩

/-- The real differential of the full coordinate change, including its
projective component. -/
theorem patch_transition_fderiv (he : e ∈ atlas ℂ (OnePoint ℂ))
    (he' : e' ∈ atlas ℂ (OnePoint ℂ)) {x : RealModel n}
    (hx : x ∈ ((patch c e).symm ≫ₕ patch c e').source) (v : RealModel n) :
    c (fderiv ℝ ((patch c e).symm ≫ₕ patch c e') x v) =
      fun i => i.elim (deriv (e.symm ≫ₕ e') (c x none) * c v none)
        (fun j => c v (Option.some j)) := by
  have hF := (transition_isometry he he' (patch_transition_source c hx)).1
  have hs := (splitCoordinates c).hasFDerivAt (x := x)
  have h := (splitCoordinates c).symm.hasFDerivAt.comp x
    (((hF.hasFDerivAt.restrictScalars ℝ).comp x hs.fst).prodMk hs.snd)
  change c (fderiv ℝ ((splitCoordinates c).symm ∘
    (fun y => (((e.symm ≫ₕ e') ∘ (fun w => (splitCoordinates c w).1)) y,
      (splitCoordinates c y).2))) x v) = _
  rw [h.fderiv]
  change c ((splitCoordinates c).symm (c v none * deriv (e.symm ≫ₕ e') (c x none),
    (splitCoordinates c v).2)) = _
  rw [splitCoordinates_symm, mul_comm]
  rfl

variable (he : e ∈ atlas ℂ (OnePoint ℂ)) (he' : e' ∈ atlas ℂ (OnePoint ℂ))
    {x : RealModel n} (hx : x ∈ ((patch c e).symm ≫ₕ patch c e').source)

include he he' hx

theorem patch_transition_rotation (v : RealModel n) :
    let F := ((patch c e).symm ≫ₕ patch c e' : RealModel n → RealModel n)
    fderiv ℝ F x (rotation c v) = rotation c (fderiv ℝ F x v) := by
  apply c.injective
  funext i
  rw [rotation_apply, patch_transition_fderiv c he he' hx, patch_transition_fderiv c he he' hx]
  cases i <;> simp [mul_left_comm]

theorem patch_transition_factor (u : RealModel n) :
    factor (-1) (c (((patch c e).symm ≫ₕ patch c e') x) none) *
      ‖c (fderiv ℝ ((patch c e).symm ≫ₕ patch c e') x u) none‖^2 =
      factor (-1) (c x none) * ‖c u none‖^2 := by
  rw [patch_transition c, patch_transition_fderiv c he he' hx]
  exact (transition_isometry he he' (patch_transition_source c hx)).2 _

theorem patch_transition_quadratic (u : RealModel n) :
    let F := ((patch c e).symm ≫ₕ patch c e' : RealModel n → RealModel n)
    coefficients c (-1) (F x) (fderiv ℝ F x u) (fderiv ℝ F x u) =
      coefficients c (-1) x u u := by
  dsimp only
  rw [coefficients_apply, coefficients_apply, pairing_self, pairing_self,
    patch_transition_factor c he he' hx, patch_transition_fderiv c he he' hx]
  rfl

/-- The full metric tensors agree after pullback by a chart transition. -/
theorem patch_transition_inner (u v : RealModel n) :
    let F := ((patch c e).symm ≫ₕ patch c e' : RealModel n → RealModel n)
    let g := ProductGeometry.metric c (-1)
    g.inner (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) = g.inner x u v := by
  let F := ((patch c e).symm ≫ₕ patch c e' : RealModel n → RealModel n)
  let L := fderiv ℝ F x
  change coefficients c (-1) (F x) (L u) (L v) = coefficients c (-1) x u v
  have h : coefficients c (-1) (F x) (L (u + v)) (L (u + v)) =
      coefficients c (-1) x (u + v) (u + v) := patch_transition_quadratic c he he' hx _
  simp only [map_add, add_apply] at h
  rw [coefficients_symm c _ (F x) (L v) (L u), coefficients_symm c _ x v u] at h
  have hu : coefficients c (-1) (F x) (L u) (L u) =
      coefficients c (-1) x u u := patch_transition_quadratic c he he' hx _
  have hv : coefficients c (-1) (F x) (L v) (L v) =
      coefficients c (-1) x v v := patch_transition_quadratic c he he' hx _
  linarith

/-- The abstract bisectional numerators also coincide on overlaps. -/
theorem patch_transition_bisectional (D : LeviCivitaData (ProductGeometry.metric c (-1)))
    (u v : RealModel n) :
    let F := ((patch c e).symm ≫ₕ patch c e' : RealModel n → RealModel n)
    let L := fderiv ℝ F x
    D.curvatureTensor (F x) (L u) (rotation c (L u)) (L v) (rotation c (L v)) =
      D.curvatureTensor x u (rotation c u) v (rotation c v) := by
  dsimp only
  rw [patch_bisectional, patch_bisectional, patch_transition_factor c he he' hx,
    patch_transition_factor c he he' hx]

end Overlaps

section Descent

open OpenPartialHomeomorph

/-- The real atlas of the compactified product, using the same splitting as
the local Levi-Civita calculation. -/
abbrev realAtlas : ChartedSpace (RealModel n) (Base m × OnePoint ℂ) where
  atlas := patch c '' atlas ℂ (OnePoint ℂ)
  chartAt x := patch c (chartAt ℂ x.2)
  mem_chart_source x := (patch_source c x).mpr (mem_chart_source _ x.2)
  chart_mem_atlas x := ⟨_, chart_mem_atlas _ x.2, rfl⟩

theorem realManifold :
    letI := realAtlas c
    IsManifold (𝓡 n) ∞ (Base m × OnePoint ℂ) := by
  let _ := realAtlas c
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
  have ht : ContDiffOn ℝ ∞ (a.symm ≫ₕ b) (a.symm ≫ₕ b).source := by
    rcases transition ha hb with h | ⟨hn,h⟩
    · exact contDiffOn_id.congr h
    · exact (contDiffOn_id.inv (fun _ hz => hn hz)).congr h
  apply ContDiffOn.mono (s := ((patch c a).symm ≫ₕ patch c b).source) _ (fun _ h => h.1)
  have h := ((splitCoordinates c).contDiff (n := ∞)).contDiffOn
    (s := ((patch c a).symm ≫ₕ patch c b).source)
  exact (splitCoordinates c).symm.contDiff.comp_contDiffOn
    ((ht.comp h.fst (fun _ hx => patch_transition_source c hx)).prodMk h.snd)

local notation "X" => Base m × OnePoint ℂ

theorem patch_symm_localDiffeomorph (he : e ∈ atlas ℂ (OnePoint ℂ)) :
    letI := realAtlas c
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (patch c e).symm := by
  let _ := realAtlas c
  let _ : IsManifold (𝓡 n) ∞ X := realManifold c
  have hc : patch c e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ X :=
    IsManifold.subset_maximalAtlas ⟨e,he,rfl⟩
  let d : PartialDiffeomorph (𝓡 n) (𝓡 n) X (RealModel n) ∞ :=
    { toPartialEquiv := (patch c e).toPartialEquiv
      open_source := (patch c e).open_source
      open_target := (patch c e).open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hc
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hc }
  exact fun x => ⟨d.symm, patch_target c he x, eqOn_refl _ _⟩

theorem transition_vector (he : e ∈ atlas ℂ (OnePoint ℂ))
    (he' : e' ∈ atlas ℂ (OnePoint ℂ)) (x x' : RealModel n)
    (hx : (patch c e).symm x = (patch c e').symm x') (u u' : RealModel n) :
    letI := realAtlas c
    mfderiv (𝓡 n) (𝓡 n) (patch c e).symm x u =
      mfderiv (𝓡 n) (𝓡 n) (patch c e').symm x' u' →
    fderiv ℝ ((patch c e).symm ≫ₕ patch c e') x u = u' := by
  let _ := realAtlas c
  let _ : IsManifold (𝓡 n) ∞ X := realManifold c
  have hc : patch c e' ∈ IsManifold.maximalAtlas (𝓡 n) ∞ X :=
    IsManifold.subset_maximalAtlas ⟨e',he',rfl⟩
  have hm := (contMDiffAt_of_mem_maximalAtlas hc
    ((patch c e').map_target (patch_target c he' x'))).mdifferentiableAt (by simp)
  have heq : (patch c e') ∘ (patch c e').symm = id :=
    funext fun y => (patch c e').right_inv (patch_target c he' y)
  intro hu
  have h1 := mfderiv_comp x (show MDifferentiableAt (𝓡 n) (𝓡 n)
    (patch c e') ((patch c e).symm x) by rw [hx]; exact hm)
      ((patch_symm_localDiffeomorph c he).mdifferentiable (by simp) x)
  have h2 := mfderiv_comp x' hm
    ((patch_symm_localDiffeomorph c he').mdifferentiable (by simp) x')
  rw [heq, mfderiv_id] at h2
  rw [mfderiv_eq_fderiv] at h1
  change fderiv ℝ ((patch c e') ∘ (patch c e).symm) x u = _
  rw [h1]
  change mfderiv (𝓡 n) (𝓡 n) (patch c e') ((patch c e).symm x)
    (mfderiv (𝓡 n) (𝓡 n) (patch c e).symm x u : RealModel n) = _
  rw [hu, hx]
  exact DFunLike.congr_fun h2.symm u'

/-- Descent of the two chart metrics to a unique smooth Riemannian metric
on the compactified product. -/
theorem global_metric_exists :
    letI := realAtlas c
    letI := realManifold c
    ∃! g : RiemannianMetric n X, ∀ e ∈ atlas ℂ (OnePoint ℂ), ∀ x u v : RealModel n,
      (ProductGeometry.metric c (-1)).inner x u v =
        g.inner ((patch c e).symm x)
          (mfderiv (𝓡 n) (𝓡 n) (patch c e).symm x u)
          (mfderiv (𝓡 n) (𝓡 n) (patch c e).symm x v) := by
  let _ := realAtlas c
  let _ : IsManifold (𝓡 n) ∞ X := realManifold c
  let I := ↥(atlas ℂ (OnePoint ℂ))
  let q (i : I) : RealModel n → X := (patch c i.val).symm
  have hq (i : I) : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (q i) :=
    patch_symm_localDiffeomorph c i.property
  have hcover (p : X) : ∃ i x, q i x = p := by
    obtain ⟨e,he,hp⟩ := patch_cover c p
    exact ⟨⟨e,he⟩, patch c e p, (patch c e).left_inv hp⟩
  have h := Poincare.Gluing.exists_unique_metric_of_covering_local_diffeomorphisms
    (P := fun _ : I => RealModel n) (fun _ => ProductGeometry.metric c (-1)) q hq hcover
  have hglue : ∃! g : RiemannianMetric n X, ∀ (i : I) (x u v : RealModel n),
      (ProductGeometry.metric c (-1)).inner x u v =
        g.inner (q i x) (mfderiv (𝓡 n) (𝓡 n) (q i) x u)
          (mfderiv (𝓡 n) (𝓡 n) (q i) x v) := by
    apply h
    intro i j x x' hx u v u' v' hu hv
    have h1 := transition_vector c i.property j.property x x' hx u u' hu
    have h2 := transition_vector c i.property j.property x x' hx v v' hv
    have hs : x ∈ ((patch c i.val).symm ≫ₕ patch c j.val).source := by
      refine ⟨patch_target c i.property x, ?_⟩
      change q i x ∈ (patch c j.val).source
      rw [hx]
      exact (patch c j.val).map_target (patch_target c j.property x')
    have he : ((patch c i.val).symm ≫ₕ patch c j.val) x = x' :=
      (congrArg (patch c j.val) hx).trans
        ((patch c j.val).right_inv (patch_target c j.property x'))
    have heq := patch_transition_inner c i.property j.property hs u v
    dsimp only at heq
    rw [h1, h2, he] at heq
    exact heq.symm
  obtain ⟨g,hg,hu⟩ := hglue
  exact ⟨g, fun e he => hg ⟨e,he⟩, fun g' h' => hu g' (fun i => h' i.val i.property)⟩

/-- The global metric in the two real projective charts. -/
def globalMetric :
    letI := realAtlas c
    letI := realManifold c
    RiemannianMetric n X :=
  (global_metric_exists c).exists.choose

theorem globalMetric_chart (he : e ∈ atlas ℂ (OnePoint ℂ)) (x u v : RealModel n) :
    letI := realAtlas c
    letI := realManifold c
    (ProductGeometry.metric c (-1)).inner x u v =
      (globalMetric c).inner ((patch c e).symm x)
        (mfderiv (𝓡 n) (𝓡 n) (patch c e).symm x u)
        (mfderiv (𝓡 n) (𝓡 n) (patch c e).symm x v) :=
  (global_metric_exists c).exists.choose_spec e he x u v

/-- The four-tensor is the curvature of the global metric, evaluated on
the images of the two complex directions under the chart differential. -/
theorem global_bisectional_chart (he : e ∈ atlas ℂ (OnePoint ℂ))
    (x u v : RealModel n) :
    letI := realAtlas c
    letI := realManifold c
    let D := (globalMetric c).leviCivitaData
    let L := mfderiv (𝓡 n) (𝓡 n) (patch c e).symm x
    D.curvatureTensor ((patch c e).symm x) (L u) (L (rotation c u)) (L v) (L (rotation c v)) =
      4 * (factor (-1) (c x none) * ‖c u none‖^2) *
          (factor (-1) (c x none) * ‖c v none‖^2) := by
  let _ := realAtlas c
  let _ : IsManifold (𝓡 n) ∞ X := realManifold c
  have h := (connection c (-1)).curvatureTensor_eq_of_local_isometry
    (globalMetric c).leviCivitaData isOpen_univ
    (patch_symm_localDiffeomorph c he).contMDiff.contMDiffOn
    (fun y _ a b => globalMetric_chart c he y a b) (mem_univ x)
    u (rotation c u) v (rotation c v)
  exact h.symm.trans (patch_bisectional c _ x u v)

theorem patch_intertwines (he : e ∈ atlas ℂ (OnePoint ℂ)) (x u : RealModel n) :
    letI := realAtlas c
    let L := mfderiv (𝓡 n) (𝓡 n) (patch c e).symm x
    L (rotation c u) = rotation c (L u) := by
  let _ := realAtlas c
  let _ : IsManifold (𝓡 n) ∞ X := realManifold c
  let p := (patch c e).symm x
  let a := chartAt ℂ p.2
  have ha : a ∈ atlas ℂ (OnePoint ℂ) := chart_mem_atlas _ _
  have hp : p ∈ (patch c a).source := mem_chart_source (RealModel n) p
  have h : x ∈ ((patch c e).symm ≫ₕ patch c a).source := ⟨patch_target c he x,hp⟩
  have hid (v : RealModel n) : mfderiv (𝓡 n) (𝓡 n) (patch c a) p v = v := by
    change mfderiv (𝓡 n) (𝓡 n) (chartAt (RealModel n) p) p v = v
    rw [mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source _ _)]
    exact tangentCoordChange_self (I := 𝓡 n) (v := v) (mem_extChartAt_source p)
  have h1 (v : RealModel n) :
      fderiv ℝ ((patch c e).symm ≫ₕ patch c a) x v =
        mfderiv (𝓡 n) (𝓡 n) (patch c e).symm x v := by
    have hf : MDifferentiableAt (𝓡 n) (𝓡 n) (patch c a) p :=
      mdifferentiableAt_atlas (I := 𝓡 n) (chart_mem_atlas _ _) (mem_chart_source _ _)
    have heq := mfderiv_comp x hf ((patch_symm_localDiffeomorph c he).mdifferentiable (by simp) x)
    rw [mfderiv_eq_fderiv] at heq
    change fderiv ℝ ((patch c a) ∘ (patch c e).symm) x v = _
    rw [heq]
    exact hid _
  have hrot := patch_transition_rotation c he ha h u
  dsimp only at hrot
  rw [h1, h1] at hrot
  exact hrot

theorem patch_invertible (he : e ∈ atlas ℂ (OnePoint ℂ)) (x : RealModel n) :
    letI := realAtlas c
    (mfderiv (𝓡 n) (𝓡 n) (patch c e).symm x).IsInvertible :=
  by
    let _ := realAtlas c
    exact ⟨(patch_symm_localDiffeomorph c he).mfderivToContinuousLinearEquiv (by simp) x, rfl⟩

open VectorField

theorem patch_pullback_rotation (he : e ∈ atlas ℂ (OnePoint ℂ))
    (V : X → RealModel n) (x : RealModel n) :
    letI := realAtlas c
    mpullback (𝓡 n) (𝓡 n) (patch c e).symm (fun p => rotation c (V p)) x =
      rotation c (mpullback (𝓡 n) (𝓡 n) (patch c e).symm V x) := by
  let _ := realAtlas c
  have hi := patch_invertible c he x
  apply hi.injective
  rw [patch_intertwines c he x, mpullback_apply, mpullback_apply,
    hi.self_apply_inverse, hi.self_apply_inverse]

theorem rotation_smooth :
    letI := realAtlas c
    letI := realManifold c
    ∀ (V : (p : X) → TangentSpace (𝓡 n) p) (p : X),
      ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) p →
      ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
        (fun y => (⟨y, rotation c (V y)⟩ : TangentBundle (𝓡 n) X)) p := by
  let _ := realAtlas c
  let _ : IsManifold (𝓡 n) ∞ X := realManifold c
  intro V p hv
  obtain ⟨e,he,hp⟩ := patch_cover c p
  let r := patch c e
  let q := (patch c e).symm
  have hr : r ∈ IsManifold.maximalAtlas (𝓡 n) ∞ X :=
    IsManifold.subset_maximalAtlas ⟨e,he,rfl⟩
  have hi (y : X) (hy : y ∈ r.source) : (mfderiv (𝓡 n) (𝓡 n) r y).IsInvertible := by
    let d : PartialDiffeomorph (𝓡 n) (𝓡 n) X (RealModel n) ∞ :=
      { toPartialEquiv := r.toPartialEquiv
        open_source := r.open_source
        open_target := r.open_target
        contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hr
        contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hr }
    exact ⟨(d.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ hy).mfderivToContinuousLinearEquiv
      (by simp),rfl⟩
  have hq := patch_symm_localDiffeomorph c he
  have hv' : ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) (q (r p)) := by
    rw [show q (r p) = p from r.left_inv hp]
    exact hv
  have hw := hv'.mpullback_vectorField_preimage (hq.contMDiff (r p))
    (patch_invertible c he _) (by simp)
  let K := complexStructure c (-1) (connection c (-1))
  have hrot := K.smooth _ (r p) hw
  have heq : (fun y => K.J y (mpullback (𝓡 n) (𝓡 n) q V y)) =
      mpullback (𝓡 n) (𝓡 n) q (fun z => rotation c (V z)) :=
    funext fun y => (patch_pullback_rotation c he V y).symm
  have heq' (y : RealModel n) := congrFun heq y
  simp only [heq'] at hrot
  apply (hrot.mpullback_vectorField_preimage (contMDiffAt_of_mem_maximalAtlas hr hp)
    (hi p hp) (by simp)).congr_of_eventuallyEq
  filter_upwards [r.open_source.mem_nhds hp] with y hy
  have hh : q ∘ r =ᶠ[𝓝 y] id :=
    Filter.eventuallyEq_of_mem (r.open_source.mem_nhds hy) (fun _ hz => r.left_inv hz)
  have hcomp := hh.mfderiv_eq (I := 𝓡 n) (I' := 𝓡 n)
  rw [mfderiv_comp y (hq.mdifferentiable (by simp) (r y))
    ((contMDiffAt_of_mem_maximalAtlas hr hy).mdifferentiableAt (by simp)), mfderiv_id] at hcomp
  have hz : rotation c (V y) = mpullback (𝓡 n) (𝓡 n) r
      (mpullback (𝓡 n) (𝓡 n) q (fun z => rotation c (V z))) y := by
    apply (hi y hy).injective
    rw [mpullback_apply, (hi y hy).self_apply_inverse]
    apply (patch_invertible c he (r y)).injective
    rw [mpullback_apply, (patch_invertible c he _).self_apply_inverse]
    exact (DFunLike.congr_fun hcomp (rotation c (V y))).trans
      (congrArg (fun z => rotation c (V z)) hh.eq_of_nhds.symm)
  simp only [hz]

/-- The pointwise complex rotations of the real atlas are a parallel
orthogonal complex structure for the descended metric. -/
def globalStructure :
    letI := realAtlas c
    letI := realManifold c
    Liu.ParallelComplexStructure (globalMetric c).leviCivitaData := by
  let _ := realAtlas c
  let _ : IsManifold (𝓡 n) ∞ X := realManifold c
  refine { J := fun _ => rotation c
           sq := fun _ => rotation_sq c
           smooth := rotation_smooth c
           isometry := ?_
           parallel := ?_ }
  · intro p u v
    obtain ⟨e,he,hp⟩ := patch_cover c p
    obtain ⟨x,rfl⟩ : ∃ x, (patch c e).symm x = p := ⟨_,(patch c e).left_inv hp⟩
    have hi := patch_invertible c he x
    obtain ⟨a, rfl⟩ := hi.surjective u
    obtain ⟨b, rfl⟩ := hi.surjective v
    change (globalMetric c).inner _ (rotation c (mfderiv (𝓡 n) (𝓡 n) (patch c e).symm x a))
      (rotation c (mfderiv (𝓡 n) (𝓡 n) (patch c e).symm x b)) = _
    erw [← patch_intertwines c he x a, ← patch_intertwines c he x b, ← globalMetric_chart c he,
      ← globalMetric_chart c he]
    exact rotation_isometry c (-1) x a b
  · intro V p hv u
    obtain ⟨e,he,hp⟩ := patch_cover c p
    obtain ⟨x,rfl⟩ : ∃ x, (patch c e).symm x = p := ⟨_,(patch c e).left_inv hp⟩
    let f := (patch c e).symm
    have hi := patch_invertible c he
    obtain ⟨a,rfl⟩ := (hi x).surjective u
    have hq := patch_symm_localDiffeomorph c he
    let K := complexStructure c (-1) (connection c (-1))
    have hw := hv.mpullback_vectorField_preimage (hq.contMDiff x) (hi x) (by simp)
    have hh := K.parallel _ x hw a
    have heq : (fun y => K.J y (mpullback (𝓡 n) (𝓡 n) f V y)) =
        mpullback (𝓡 n) (𝓡 n) f (fun z => rotation c (V z)) :=
      funext fun y => (patch_pullback_rotation c he V y).symm
    have ht (W : (p : X) → TangentSpace (𝓡 n) p)
        (hW : ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% W) (f x)) :=
      (connection c (-1)).connection_mpullback_of_metric_pullback
        (globalMetric c).leviCivitaData (hq.contMDiff x) (Eventually.of_forall hi)
        (Eventually.of_forall (globalMetric_chart c he)) (hW.mdifferentiableAt (by simp)) a
    rw [heq, ht _ (rotation_smooth c V _ hv), ht V hv] at hh
    have hr := congrArg (mfderiv (𝓡 n) (𝓡 n) f x) hh
    change _ = mfderiv (𝓡 n) (𝓡 n) f x (rotation c _) at hr
    rw [patch_intertwines c he x, (hi x).self_apply_inverse, (hi x).self_apply_inverse] at hr
    exact hr

theorem global_nonnegative :
    letI := realAtlas c
    letI := realManifold c
    (globalStructure c).NonnegativeBisectional := by
  let _ := realAtlas c
  let _ : IsManifold (𝓡 n) ∞ X := realManifold c
  intro p u v
  obtain ⟨e,he,hp⟩ := patch_cover c p
  obtain ⟨x,rfl⟩ : ∃ x, (patch c e).symm x = p := ⟨_,(patch c e).left_inv hp⟩
  have hi := patch_invertible c he x
  obtain ⟨a, rfl⟩ := hi.surjective u
  obtain ⟨b, rfl⟩ := hi.surjective v
  let L := mfderiv (𝓡 n) (𝓡 n) (patch c e).symm x
  change 0 ≤ (globalMetric c).leviCivitaData.curvatureTensor ((patch c e).symm x)
    (L a) (rotation c (L a)) (L b) (rotation c (L b))
  erw [← patch_intertwines c he x a, ← patch_intertwines c he x b, global_bisectional_chart c he]
  have hpos := factor_pos (-1) (c x none)
  positivity

/-- The complex coordinates used for the growth-space calculation are
compatible with the descended parallel complex structure. -/
theorem global_atlas_compatible :
    letI := realAtlas c
    letI := realManifold c
    letI := coordinateAtlas m
    (globalStructure c).AtlasCompatible (m+1) := by
  let _ := realAtlas c
  let _ : IsManifold (𝓡 n) ∞ X := realManifold c
  let _ := coordinateAtlas m
  intro p
  let L := (complexSplit m).trans (coordinates m)
  let f : RealModel n ≃L[ℝ] (Fin (m+1) → ℂ) :=
    c.trans (L.toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv
  have hf : chartAt (Fin (m+1) → ℂ) p =ᶠ[𝓝 p] f ∘ chartAt (RealModel n) p := by
    refine Eventually.of_forall fun y => ?_
    change coordinates m (y.1, chartAt ℂ p.2 y.2) =
      L (c ((splitCoordinates c).symm (chartAt ℂ p.2 y.2,y.1)))
    rw [splitCoordinates_symm]
    rfl
  have hchart : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (chartAt (RealModel n) p) p :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source _ _)
  have hlin : ContMDiffAt (𝓡 n) 𝓘(ℝ, Fin (m+1) → ℂ) ∞ f (chartAt (RealModel n) p p) :=
    f.contDiff.contDiffAt.contMDiffAt
  refine ⟨(hlin.comp p hchart).congr_of_eventuallyEq hf, fun w => ?_⟩
  have hder (v : RealModel n) :
      mvfderiv (𝓡 n) (chartAt (Fin (m+1) → ℂ) p) p v = f v := by
    rw [mvfderiv, hf.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, Fin (m+1) → ℂ)),
      mfderiv_comp p (hlin.mdifferentiableAt (by simp)) (hchart.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv,
      mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source _ _)]
    exact congrArg f (tangentCoordChange_self (I := 𝓡 n) (v := v) (mem_extChartAt_source p))
  change mvfderiv (𝓡 n) (chartAt (Fin (m+1) → ℂ) p) p (rotation c w) =
    Complex.I • mvfderiv (𝓡 n) (chartAt (Fin (m+1) → ℂ) p) p w
  erw [hder, hder]
  have hr : c (rotation c w) = Complex.I • c w := funext (rotation_apply c w)
  change L (c (rotation c w)) = Complex.I • L (c w)
  rw [hr, map_smul]

section GlobalModel

attribute [-instance] Prod.pseudoMetricSpaceMax Prod.metricSpaceMax

/-- The Riemannian metric on the full product has nonnegative holomorphic
bisectional curvature and a parallel complex structure compatible with
the atlas of the sharpness example. In both charts its tangent quadratic
form is the metric differential of the explicit product distance. -/
theorem projective_product_kahler (m : ℕ) :
    let n := 2 * (Fintype.card (Fin m) + 1)
    let c := ProductGeometry.coordinates (Fin m)
    letI := realAtlas c
    letI := realManifold c
    letI := coordinateAtlas m
    letI := productMetric (Base m) (OnePoint ℂ)
    let g := globalMetric c
    let K := globalStructure c
    K.AtlasCompatible (m+1) ∧ K.NonnegativeBisectional ∧
      ∀ e ∈ atlas ℂ (OnePoint ℂ), ∀ x u : RealModel n,
        let q := (patch c e).symm
        let v := mfderiv (𝓡 n) (𝓡 n) q x u
        Tendsto (fun t : ℝ => dist (q x) (q (x + t • u)) ^ 2 / t^2)
          (𝓝[≠] 0) (𝓝 (g.inner (q x) v v)) := by
  let c := ProductGeometry.coordinates (Fin m)
  refine ⟨global_atlas_compatible c, global_nonnegative c, fun e he x u => ?_⟩
  have h := patch_metric_differential c he x u
  rw [globalMetric_chart c he] at h
  exact h

end GlobalModel

end Descent

end KahlerRigidity.CompactFactor.ProjectiveLine
