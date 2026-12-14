import KahlerRigidity.CheegerColding.AffineRay
import KahlerRigidity.CheegerColding.Amplification

/-! # Global exponential parameters for a holomorphic tuple -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Filter MeasureTheory Metric
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding



variable {m n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
local notation "E" => (Fin n → ℂ)

omit [ConnectedSpace X] [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] [IsManifold (𝓡 m) ∞ X] in
private theorem scalar_deriv {p : X} {F : X → E}
    (hf : MDifferentiableAt (𝓡 m) 𝓘(ℝ, E) F p)
    (L : E →L[ℝ] ℝ) (w : TangentSpace (𝓡 m) p) :
    mvfderiv (𝓡 m) (L ∘ F) p w = L (mvfderiv (𝓡 m) F p w) := by
  rw [mvfderiv_comp p L.differentiableAt.mdifferentiableAt hf]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv, mfderiv_eq_fderiv,
    ContinuousLinearMap.fderiv]
  rfl

/-- The same exponential map works for all scalar components. -/
theorem holomorphic_affine_rays
    (ha : K.AtlasCompatible n) (hc : MetricComplete g) (hb : K.NonnegativeBisectional)
    {F : X → E} (hf : ∀ j, (fun y => F y j) ∈ holomorphicAlgebra n)
    (hn : ∀ j x y,
      g.inner x (D.gradient (fun z => (F z j).re) x) (D.gradient (fun z => (F z j).re) x) =
      g.inner y (D.gradient (fun z => (F z j).re) y) (D.gradient (fun z => (F z j).re) y))
    (p : X) :
    ∃ e : TangentSpace (𝓡 m) p → X, Function.Surjective e ∧
      ∀ v, F (e v) = F p + mvfderiv (𝓡 m) F p v := by
  obtain ⟨e,he,hr⟩ := exists_affine_ray g D hc (K.ricci_nonneg hb) p
  have hd : MDifferentiableAt (𝓡 m) 𝓘(ℝ, E) F p := by
    have ht (j : Fin n) : MDifferentiableAt (𝓡 m) 𝓘(ℝ, ℂ) (fun y => F y j) p :=
      ((K.smooth_and_linear ha (hf j)).1 p).mdifferentiableAt (by simp)
    rw [mdifferentiableAt_iff]
    exact ⟨continuousAt_pi.mpr fun j => (ht j).continuousAt,
      differentiableWithinAt_pi.mpr fun j => (ht j).differentiableWithinAt_writtenInExtChartAt⟩
  refine ⟨e,he,fun w => ?_⟩
  funext j
  let u := fun z => (F z j).re
  let v := fun z => (F z j).im
  obtain ⟨hs,hl⟩ := K.smooth_and_linear ha (hf j)
  obtain ⟨hu,hv⟩ := smooth_parts hs
  have hcr := K.isCR_of_mvfderiv hs hl
  have hh := K.laplacian_pair hu hv hcr
  have hvn (x y : X) :
      g.inner x (D.gradient v x) (D.gradient v x) =
      g.inner y (D.gradient v y) (D.gradient v y) := by
    rw [K.gradient_im hcr, K.isometry, K.isometry]
    exact hn j x y
  have hru := hr u hu (fun y => (hh y).1) (hn j) w
  have hrv := hr v hv (fun y => (hh y).2) hvn w
  let L : E →L[ℝ] ℂ := ContinuousLinearMap.proj j
  apply Complex.ext
  · change u (e w) = u p + (Complex.reCLM.comp L) (mvfderiv (𝓡 m) F p w)
    rw [← scalar_deriv hd]
    exact hru
  · change v (e w) = v p + (Complex.imCLM.comp L) (mvfderiv (𝓡 m) F p w)
    rw [← scalar_deriv hd]
    exact hrv

end KahlerRigidity.Liu.ParallelComplexStructure
