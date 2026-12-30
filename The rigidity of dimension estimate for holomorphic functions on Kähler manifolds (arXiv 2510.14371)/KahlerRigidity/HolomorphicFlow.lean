/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0 as described in the file LICENSE.
The chart description of an integral curve variation adapts
PoincareConjecture 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/Splitting/ParallelGradient/FlowIsometry.lean.
-/
import KahlerRigidity.ParallelTranslation
import KahlerRigidity.LiuParallel
import KahlerRigidity.LiuAtlas

/-!
# Complex linearity of parallel translations

In a variation through integral curves of a parallel gradient, the
variation field is parallel. Uniqueness of parallel transport now
identifies the variation in direction `J v` with `J` applied to the
variation in direction `v`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8

open Set Filter VectorField PoincareMT PoincareMT.RiemannianMetric
open PoincareMT.ConnectionAlongCurve PoincareMT.ConnectionVariation
open PoincareMT.CoordinateExponential
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.ParallelTranslation

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} {f : X → ℝ}
  (T : ParallelTranslation D f)

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "I₀" => (𝓡 n)

/-- The orbit of a fixed point is smooth. -/
theorem smooth_orbit (x : X) : ContMDiff 𝓘(ℝ, ℝ) I₀ ∞ (fun s => T.flow s x) :=
  T.smooth.comp (contMDiff_id.prodMk contMDiff_const)

/-- Each time slice of the flow is smooth in the initial data. -/
theorem smooth_slice (t : ℝ) : ContMDiff I₀ I₀ ∞ (T.flow t) :=
  T.smooth.comp (contMDiff_const.prodMk contMDiff_id)

/-- In fixed input and output charts, the spatial derivative reads the
variation field in the output chart. -/
private theorem variation_in_chart (a x : X) (v : TangentSpace I₀ x) (s : ℝ)
    (ha : T.flow s x ∈ (extChartAt I₀ a).source) :
    let c := extChartAt I₀ a
    let d := extChartAt I₀ x
    fderiv ℝ (c ∘ T.flow s ∘ d.symm) (d x) v =
      mfderiv I₀ I₀ c (T.flow s x) (mfderiv I₀ I₀ (T.flow s) x v) := by
  intro c d
  have hx : d.symm (d x) = x := extChartAt_to_inv x
  have hd : MDifferentiableAt I₀ I₀ d.symm (d x) :=
    ((contMDiffWithinAt_extChartAt_symm_target (I := I₀) (n := ∞) x
      (mem_extChartAt_target x)).contMDiffAt (extChartAt_target_mem_nhds x)).mdifferentiableAt
        (by simp)
  have hid : mfderiv I₀ I₀ d.symm (d x) = ContinuousLinearMap.id ℝ _ := by
    simpa only [ModelWithCorners.range_eq_univ,mfderivWithin_univ] using
      (mfderivWithin_range_extChartAt_symm (I := I₀) (x := x))
  have hs := (T.smooth_slice s).mdifferentiable (by simp) (d.symm (d x))
  have hc : MDifferentiableAt I₀ I₀ c (T.flow s (d.symm (d x))) := by
    rw [hx]
    exact mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using ha)
  have he := mfderiv_comp (d x) hc (hs.comp (d x) hd)
  rw [mfderiv_comp (d x) hs hd,hid,ContinuousLinearMap.comp_id,mfderiv_eq_fderiv] at he
  change fderiv ℝ (c ∘ T.flow s ∘ d.symm) (d x) =
    (mfderiv I₀ I₀ c (T.flow s (d.symm (d x)))).comp
      (mfderiv I₀ I₀ (T.flow s) (d.symm (d x))) at he
  rw [hx] at he
  exact congrArg (fun L => L v) he

private theorem smooth_variation {q : ℝ × E → E} {t : ℝ} {p : E}
    (hq : ContDiffAt ℝ ∞ q (t,p)) (v : E) :
    ContDiffAt ℝ ∞ (fun s => fderiv ℝ (fun y => q (s,y)) p v) t := by
  have hc : ContDiffAt ℝ ∞ (fun s : ℝ => (s,p)) t :=
    contDiffAt_id.prodMk contDiffAt_const
  have he : (fun s => fderiv ℝ (fun y => q (s,y)) p v) =ᶠ[𝓝 t]
      fun s => fderiv ℝ q (s,p) (0,v) := by
    have h := ((hq.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually
      (by decide)).mono fun a ha => ha.differentiableAt one_ne_zero
    filter_upwards [hc.continuousAt.eventually h] with s hs
    have h' := hs.hasFDerivAt.comp p
      ((hasFDerivAt_const (c := s) p).prodMk (hasFDerivAt_id p))
    simpa [Function.comp_def] using congrArg (fun L : E →L[ℝ] E => L v) h'.fderiv
  exact (((hq.fderiv_right (m := ∞) (by simp)).comp t hc).clm_apply
    contDiffAt_const).congr_of_eventuallyEq he

private theorem curve_equation (a y : X) (t : ℝ)
    (hy : T.flow t y ∈ (extChartAt I₀ a).source) :
    let c := extChartAt I₀ a
    let G := mpullback I₀ I₀ c.symm (D.gradient f)
    HasDerivAt (fun s => c (T.flow s y)) (G (c (T.flow t y))) t := by
  intro c G
  have h := mpullback_gradient_eq_chart_gradient (D := D) (f := f) a (c.map_source hy)
  change G (c (T.flow t y)) = mfderiv I₀ I₀ c (c.symm (c (T.flow t y)))
    (D.gradient f (c.symm (c (T.flow t y)))) at h
  rw [c.left_inv hy] at h
  rw [h]
  exact hasDerivAt_chart_integralCurve (T.curve y) a t
    (by simpa only [extChartAt_source] using hy)

/-- The flow differential solves the parallel transport equation on
the whole orbit. The computation is local at any chosen time. -/
theorem variation_parallel (x : X) (v : TangentSpace I₀ x) (t : ℝ) :
    let γ := fun s => T.flow s x
    let V := fun s => mfderiv I₀ I₀ (T.flow s) x v
    ContDiffAt ℝ ∞ (chartField γ (γ t) V) t ∧
      manifoldCovDerivAlong g γ V 1 t = 0 := by
  intro γ V
  let c := extChartAt I₀ (γ t)
  let d := extChartAt I₀ x
  let q : ℝ × E → E := fun z => c (T.flow z.1 (d.symm z.2))
  let G := mpullback I₀ I₀ c.symm (D.gradient f)
  let B := g.pullbackCoefficients c.symm
  have hx : d.symm (d x) = x := extChartAt_to_inv x
  have hqt : q (t,d x) = c (γ t) := by simp only [q,hx,γ]
  have hct : q (t,d x) ∈ c.target := by rw [hqt]; exact mem_extChartAt_target _
  have hd : ContMDiffAt I₀ I₀ ∞ d.symm (d x) :=
    (contMDiffWithinAt_extChartAt_symm_target (I := I₀) (n := ∞) x
      (mem_extChartAt_target x)).contMDiffAt (extChartAt_target_mem_nhds x)
  have hq : ContDiffAt ℝ ∞ q (t,d x) := by
    have hp : ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I₀) ∞
        (fun z : ℝ × E => (z.1,d.symm z.2)) (t,d x) :=
      (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst).prodMk
        (hd.comp (t,d x) (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd))
    have hc : ContMDiffAt I₀ I₀ ∞ c (T.flow t (d.symm (d x))) := by
      rw [hx]
      exact contMDiffAt_extChartAt
    exact contMDiffAt_iff_contDiffAt.mp (hc.comp (t,d x) ((T.smooth _).comp (t,d x) hp))
  have hγ := T.smooth_orbit x t
  have hsrc : c.source ∈ 𝓝 (γ t) :=
    (isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _)
  have hv : chartField γ (γ t) V =ᶠ[𝓝 t] fun s => fderiv ℝ (fun y => q (s,y)) (d x) v := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds hsrc] with s hs
    exact (T.variation_in_chart (γ t) x v s hs).symm
  have hs := (smooth_variation hq v).congr_of_eventuallyEq hv
  refine ⟨hs, ?_⟩
  have ht : ∀ᶠ y in 𝓝 (d x), HasDerivAt (fun s => q (s,y)) (G (q (t,y))) t := by
    have hm := ((T.smooth_slice t _).comp (d x) hd).continuousAt
    have hy : c.source ∈ 𝓝 ((T.flow t ∘ d.symm) (d x)) := by
      rwa [Function.comp_apply,hx]
    filter_upwards [hm.preimage_mem_nhds hy] with y hy
    exact T.curve_equation _ _ _ hy
  have hqt' : DifferentiableAt ℝ (fun y => q (t,y)) (d x) :=
    (hq.differentiableAt (by simp)).comp (d x)
      ((differentiableAt_const t).prodMk differentiableAt_id)
  have hG : DifferentiableAt ℝ G (q (t,d x)) :=
    (contDiffAt_mpullback_gradient T.potential (γ t) hct).differentiableAt (by simp)
  have he := (hG.hasFDerivAt.comp (d x) hqt'.hasFDerivAt).fderiv
  simp only [Function.comp_def] at he
  have hvar := hasDerivAt_variation hq ht v
  rw [he,ContinuousLinearMap.comp_apply] at hvar
  have hV := hvar.congr_of_eventuallyEq hv
  have hB : DifferentiableAt ℝ B (q (t,d x)) :=
    ((g.contDiffOn_chartCoefficients (γ t)).contDiffAt
      (extChartAt_target_mem_nhds' hct)).differentiableAt (by simp)
  have heq : fderiv ℝ G (q (t,d x)) (chartField γ (γ t) V t) =
      parallelCoefficient B (c ∘ γ) t (chartField γ (γ t) V t) := by
    have hder : deriv (c ∘ γ) t = G (c (γ t)) :=
      (T.curve_equation (γ t) x t (mem_extChartAt_source _)).deriv
    have hc := fderiv_mpullback_gradient_eq_neg_christoffel T.potential T.parallel
      (γ t) hct (chartField γ (γ t) V t)
    refine hc.trans ?_
    unfold parallelCoefficient
    rw [hder, Function.comp_apply, ← hqt,neg_apply]
    exact congrArg Neg.neg (christoffelBilinear_symm hB
      (Eventually.of_forall fun _ _ _ => g.symm _ _ _) _ _)
  have hev : chartField γ (γ t) V t = fderiv ℝ (fun y => q (t,y)) (d x) v := hv.self_of_nhds
  rw [← hev,heq] at hV
  apply (isInvertible_mfderiv_extChartAt (I := I₀) (mem_extChartAt_source (γ t))).injective
  rw [map_zero]
  have h := (hasDerivAt_chartField g hγ (mem_extChartAt_source _) (hs.differentiableAt
    (by simp))).unique hV
  exact add_right_cancel (h.trans (zero_add _).symm)

/-- Along a smooth curve, parallel fields agreeing at zero agree at every
time, including negative times. Work in a parallel frame on a compact
interval containing both times. -/
theorem parallel_unique {γ : ℝ → X} (hγ : ContMDiff 𝓘(ℝ, ℝ) I₀ ∞ γ)
    {V W : (s : ℝ) → TangentSpace I₀ (γ s)}
    (hV : ∀ s, ContDiffAt ℝ ∞ (chartField γ (γ s) V) s ∧
      manifoldCovDerivAlong g γ V 1 s = 0)
    (hW : ∀ s, ContDiffAt ℝ ∞ (chartField γ (γ s) W) s ∧
      manifoldCovDerivAlong g γ W 1 s = 0)
    (h0 : V 0 = W 0) (t : ℝ) : V t = W t := by
  let a := min 0 t - 1
  let b := max 0 t + 1
  have hab : a < b := by unfold a b; grind
  have ha : 0 ∈ Icc a b := by unfold a b; simp only [mem_Icc]; grind
  have hb : t ∈ Icc a b := by unfold a b; simp only [mem_Icc]; grind
  obtain ⟨P, _, hi, hP, _⟩ := exists_manifold_parallel_transport g hab isOpen_univ
    hγ.contMDiffOn (subset_univ _)
  have hconst (Z : (s : ℝ) → TangentSpace I₀ (γ s))
      (hZ : ∀ s, ContDiffAt ℝ ∞ (chartField γ (γ s) Z) s ∧
        manifoldCovDerivAlong g γ Z 1 s = 0) :
      (P t).inverse (Z t) = (P 0).inverse (Z 0) := by
    have hd (r : ℝ) (hr : r ∈ Icc a b) :
        HasDerivAt (fun z => (P z).inverse (Z z)) 0 r := by
      have hd' := inverse_manifold_parallel_hasDerivAt g hab hr hi (hγ r) (hP r hr)
        ((hZ r).1.differentiableAt (by simp))
      rwa [(hZ r).2, map_zero] at hd'
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hd r hr).hasDerivWithinAt)
      (C := 0) (fun _ _ => by simp) (convex_Icc a b) ha hb
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using h
  have he := hconst V hV
  rw [h0, ← hconst W hW] at he
  have he' := congrArg (P t) he
  rwa [(hi t hb).self_apply_inverse, (hi t hb).self_apply_inverse] at he'

/-- A parallel gradient flow commutes with the complex structure on
tangent spaces. -/
theorem preserves_complex_structure (K : Liu.ParallelComplexStructure D)
    (t : ℝ) (x : X) (v : TangentSpace I₀ x) :
    mfderiv I₀ I₀ (T.flow t) x (K.J x v) =
      K.J (T.flow t x) (mfderiv I₀ I₀ (T.flow t) x v) := by
  refine parallel_unique (T.smooth_orbit x) (T.variation_parallel x (K.J x v))
    (fun s => K.parallel_along_curve (T.smooth_orbit x s)
      (T.variation_parallel x v s).1 (T.variation_parallel x v s).2) ?_ t
  have h0 : T.flow 0 = id := funext T.zero
  change mfderiv I₀ I₀ (T.flow 0) x (K.J x v) =
    K.J (T.flow 0 x) (mfderiv I₀ I₀ (T.flow 0) x v)
  rw [h0, mfderiv_id]
  rfl

/-- All parallel gradients are carried to themselves by this flow. -/
theorem preserves_gradient {u : X → ℝ}
    (hu : ContMDiff I₀ 𝓘(ℝ, ℝ) ∞ u) (hz : HasZeroHessian D u)
    (t : ℝ) (x : X) :
    mfderiv I₀ I₀ (T.flow t) x (D.gradient u x) = D.gradient u (T.flow t x) := by
  refine parallel_unique (T.smooth_orbit x) (T.variation_parallel x (D.gradient u x))
    (W := fun s => D.gradient u (T.flow s x)) ?_ ?_ t
  · intro s
    obtain ⟨hs, hd⟩ := Liu.connection_along_curve D (T.smooth_orbit x s)
      (D.contMDiff_gradient hu _)
    exact ⟨hs, hd.trans (connection_gradient_eq_zero_of_hasZeroHessian hu hz _ _)⟩
  · have h0 : T.flow 0 = id := funext T.zero
    change mfderiv I₀ I₀ (T.flow 0) x (D.gradient u x) = D.gradient u (T.flow 0 x)
    rw [h0, mfderiv_id]
    rfl

end KahlerRigidity.ParallelTranslation
