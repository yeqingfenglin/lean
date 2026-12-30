import KahlerRigidity.VectorHolomorphicBasic
import KahlerRigidity.RealInverse
import KahlerRigidity.JetInterpolation
import KahlerRigidity.Manifold

/-!
# Recovering tangent vectors from contractions

The coordinate contractions determine a vector even where the chosen
measurable representative has no pointwise regularity. Continuity of
the derivative of a smooth chart transition upgrades an almost everywhere
chain rule to an identity at every point of the chart.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "Iᵣ" => 𝓡 (m+1)
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ, E)
local notation "C" => 𝓘(ℂ, ℂ)
local notation "TX" => TangentSpace (𝓡 (m+1))
local notation "TM" => (∀ x : X, TangentSpace (𝓡 (m+1)) x)
variable {V : (y : X) → TangentSpace (𝓡 (m+1)) y} {θ : X → ℝ} {p : X} {Ω U : Set X}

omit [MeasurableSpace X] [BorelSpace X] in
theorem chart_action (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (p : X) {f : X → ℂ} (hf : f ∈ holomorphicAlgebra n) :
    let c := chartAt E p
    ContinuousOn (fun y => fderiv ℝ (f ∘ c.symm) (c y)) c.source ∧
    ∀ y ∈ c.source, ∀ v : TX y, mvfderiv Iᵣ f y v =
      fderiv ℝ (f ∘ c.symm) (c y) (mvfderiv Iᵣ c y v) := by
  intro c
  have hc : MDifferentiableOn Iₙ Iₙ c c.source := (mdifferentiable_chart (I:=Iₙ) p).1
  have hd (y : X) (hy : y ∈ c.source) : ContDiffAt ℝ ∞ (f ∘ c.symm) (c y) :=
    (((K.smooth_and_linear ha hf).1 _).comp _
      (K.contMDiffAt_chart_symm ha hdim c hc (c.map_source hy))).contDiffAt
  constructor
  · intro y hy
    exact (((hd y hy).fderiv_right (m := ∞) (by simp)).continuousAt.comp
      (c.continuousAt hy)).continuousWithinAt
  intro y hy v
  have h : f =ᶠ[𝓝 y] (f ∘ c.symm) ∘ c :=
    (c.open_source.eventually_mem hy).mono fun z hz => congrArg f (c.left_inv hz).symm
  have he : mvfderiv Iᵣ f y = mvfderiv Iᵣ ((f ∘ c.symm) ∘ c) y := by
    unfold mvfderiv
    rw [h.mfderiv_eq (I := Iᵣ) (I' := 𝓘(ℝ,ℂ)), h.eq_of_nhds]
  rw [he]
  unfold mvfderiv
  rw [mfderiv_comp y ((hd y hy).differentiableAt (by simp)).mdifferentiableAt
      ((K.contMDiffAt_chart_of_holomorphic ha c hc hy).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv]
  rfl

theorem chart_tangent (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    [g.volumeMeasure.IsOpenPosMeasure] (p : X) (ho : IsOpen U) (hp : p ∈ U)
    (hs : U ⊆ (chartAt E p).source)
    {F : X → E} (hF : ContinuousOn F U)
    (he : F =ᵐ[g.volumeMeasure.restrict U] fun x => mvfderiv Iᵣ (chartAt E p) x (V x)) :
    ∃ v : TX p, ∀ f ∈ holomorphicAlgebra n, ∀ H : X → ℂ, ContinuousOn H U →
      (H =ᵐ[g.volumeMeasure.restrict U] fun x => mvfderiv Iᵣ f x (V x)) →
      H p = mvfderiv Iᵣ f p v := by
  obtain ⟨v,hv⟩ := (K.bijective_chartAt_mvfderiv ha hdim p (hs hp)).2 (F p)
  refine ⟨v,fun f hf H hH hae => ?_⟩
  obtain ⟨hc,hd⟩ := chart_action K ha hdim p hf
  rw [hd _ (hs hp),hv]
  refine Measure.eqOn_open_of_ae_eq (μ := g.volumeMeasure) ?_ ho hH
    ((hc.mono hs).clm_apply hF) hp
  filter_upwards [hae,he,ae_restrict_mem ho.measurableSet] with x hx hx' hxU
  rw [hx,hx',hd _ (hs hxU)]

omit [MeasurableSpace X] [BorelSpace X] in
/-- Extend the directional derivative from the holomorphic subspace.
Only its restriction to that subspace is geometrically significant. -/
theorem extend_action (ha : K.AtlasCompatible n) (W : TM) :
    ∃ L : Module.End ℂ (X → ℂ), ∀ f ∈ holomorphicAlgebra n, ∀ x,
      L f x = mvfderiv Iᵣ f x (W x) := by
  let P := (holomorphicAlgebra (X := X) n).toSubmodule
  have hs (f : P) : ContMDiff Iᵣ 𝓘(ℝ,ℂ) ∞ f.val := (K.smooth_and_linear ha f.property).1
  let G : P →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun f x => mvfderiv Iᵣ f.val x (W x)
      map_add' := by
        intro f g
        funext x
        change mvfderiv Iᵣ (f.val + g.val) x (W x) =
          mvfderiv Iᵣ f.val x (W x) + mvfderiv Iᵣ g.val x (W x)
        rw [mvfderiv_add ((hs f x).mdifferentiableAt (by simp))
          ((hs g x).mdifferentiableAt (by simp)),add_apply]
      map_smul' := by
        intro a f
        funext x
        let T : ℂ →L[ℝ] ℂ := a • ContinuousLinearMap.id ℝ ℂ
        change mvfderiv Iᵣ (T ∘ f.val) x (W x) = a • mvfderiv Iᵣ f.val x (W x)
        exact UniformWeight.mvfderiv_linear (hs f x) T (W x) }
  obtain ⟨L,hL⟩ := G.exists_extend
  exact ⟨L,fun f hf x => congrFun (DFunLike.congr_fun hL (⟨f,hf⟩ : P)) x⟩

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
