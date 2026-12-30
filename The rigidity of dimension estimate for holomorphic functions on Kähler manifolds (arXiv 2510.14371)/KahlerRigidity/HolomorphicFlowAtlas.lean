import KahlerRigidity.HolomorphicFlow

/-!
# Holomorphicity of parallel gradient flows

The forward chart compatibility suffices for maps from complex vector
spaces. To differentiate a time slice in the original complex atlas, we
also specify real differentiability of the inverse complex chart at its
center. This extra condition is kept separate throughout.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter VectorField PoincareMT PoincareMT.RiemannianMetric
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.ParallelTranslation

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {n d : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} {f : X → ℝ}
  (T : ParallelTranslation D f) (K : Liu.ParallelComplexStructure D)
  [ChartedSpace (Fin d → ℂ) X]

local notation "I₀" => (𝓡 n)
local notation "C" => (Fin d → ℂ)
local notation "R" => 𝓘(ℝ, C)
local notation "I₁" => 𝓘(ℂ, C)

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]

private theorem complex_differentiable {F : A → C} {z : A}
    (hf : DifferentiableAt ℝ F z)
    (h : ∀ v : A, fderiv ℝ F z (Complex.I • v) = Complex.I • fderiv ℝ F z v) :
    DifferentiableAt ℂ F z := by
  let L : A →L[ℝ] C := fderiv ℝ F z
  have hL (a : ℂ) (v : A) : L (a • v) = a • L v := by
    have hI : L (Complex.I • v) = Complex.I • L v := h v
    rw [← Complex.re_add_im a, add_smul, add_smul, mul_smul, mul_smul,
      Complex.coe_smul, Complex.coe_smul, Complex.coe_smul, Complex.coe_smul,
      map_add, map_smul, map_smul, hI]
  let M : A →L[ℂ] C :=
    { toFun := L
      map_add' := map_add L
      map_smul' := hL
      cont := L.continuous }
  exact (differentiableAt_iff_restrictScalars ℝ hf).mpr ⟨M, rfl⟩

/-- A real differentiable parametrization with complex-linear differential
is holomorphic in the given complex atlas. -/
theorem holomorphic_parametrization (ha : K.AtlasCompatible d)
    {F : A → X} {z : A} (hF : MDifferentiableAt 𝓘(ℝ, A) I₀ F z)
    (hJ : ∀ v : A, mfderiv 𝓘(ℝ, A) I₀ F z (Complex.I • v) =
      K.J (F z) (mfderiv 𝓘(ℝ, A) I₀ F z v)) :
    MDifferentiableAt 𝓘(ℂ, A) I₁ F z := by
  let c := chartAt C (F z)
  obtain ⟨hc, hcJ⟩ := ha (F z)
  have hc' : MDifferentiableAt I₀ R c (F z) := hc.mdifferentiableAt (by simp)
  refine mdifferentiableAt_iff_target.mpr ⟨hF.continuousAt, ?_⟩
  change MDifferentiableAt 𝓘(ℂ, A) I₁ (c ∘ F) z
  apply mdifferentiableAt_iff_differentiableAt.mpr
  apply complex_differentiable (hc'.comp z hF).differentiableAt
  intro v
  rw [← mfderiv_eq_fderiv, mfderiv_comp z hc' hF]
  change mvfderiv I₀ c (F z) (mfderiv 𝓘(ℝ, A) I₀ F z (Complex.I • v)) =
    Complex.I • mvfderiv I₀ c (F z) (mfderiv 𝓘(ℝ, A) I₀ F z v)
  rw [hJ]
  exact hcJ _

/-- The inverse chart property of the underlying real manifold. -/
def RealInverseCharts (n d : ℕ) (X : Type*) [MetricSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [ChartedSpace (Fin d → ℂ) X] : Prop :=
  ∀ x : X, let c := chartAt (Fin d → ℂ) x
    MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) (𝓡 n) c.symm (c x)

theorem inverse_chart_linear (ha : K.AtlasCompatible d) (hi : RealInverseCharts n d X)
    (x : X) (v : C) :
    let c := chartAt C x
    mfderiv R I₀ c.symm (c x) (Complex.I • v) =
      K.J (c.symm (c x)) (mfderiv R I₀ c.symm (c x) v) := by
  intro c
  have hx : x ∈ c.source := mem_chart_source _ _
  have hx' : c x ∈ c.target := c.map_source hx
  have h₀ := c.left_inv hx
  have hc : MDifferentiableAt I₀ R c x := (ha x).1.mdifferentiableAt (by simp)
  have hc' : MDifferentiableAt I₀ R c (c.symm (c x)) := by rwa [h₀]
  have hd : MDifferentiableAt R I₀ c.symm (c x) := hi x
  have hright : (c ∘ c.symm) =ᶠ[𝓝 (c x)] id := by
    filter_upwards [c.open_target.mem_nhds hx'] with y hy using c.right_inv hy
  have hleft : (c.symm ∘ c) =ᶠ[𝓝 x] id := by
    filter_upwards [c.open_source.mem_nhds hx] with y hy using c.left_inv hy
  have hr := hright.mfderiv_eq (I := R) (I' := R)
  have hl := hleft.mfderiv_eq (I := I₀) (I' := I₀)
  rw [mfderiv_comp (c x) hc' hd, mfderiv_id, h₀] at hr
  rw [mfderiv_comp x hd hc, mfderiv_id] at hl
  have hv : mvfderiv I₀ c x (mfderiv R I₀ c.symm (c x) v) = v :=
    congrArg (fun L => L v) hr
  have hJ : ∀ w, mvfderiv I₀ c x (K.J x w) = Complex.I • mvfderiv I₀ c x w :=
    (ha x).2
  change (show EuclideanSpace ℝ (Fin n) from mfderiv R I₀ c.symm (c x) (Complex.I • v)) =
    K.J (c.symm (c x)) (mfderiv R I₀ c.symm (c x) v)
  rw [h₀]
  have he (w : TangentSpace I₀ x) : mfderiv R I₀ c.symm (c x) (mvfderiv I₀ c x w) = w :=
    congrArg (fun L => L w) hl
  exact (congrArg (mfderiv R I₀ c.symm (c x))
    ((hJ (mfderiv R I₀ c.symm (c x) v)).trans (congrArg (Complex.I • ·) hv)).symm).trans
      (he _)

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X]

/-- Each time slice is holomorphic in the compatible complex atlas. -/
theorem holomorphic_slice (ha : K.AtlasCompatible d) (hi : RealInverseCharts n d X)
    (t : ℝ) : MDifferentiable I₁ I₁ (T.flow t) := by
  intro x
  let c := chartAt C x
  apply (mdifferentiableAt_iff_source_of_mem_source (mem_chart_source C x)).mpr
  apply MDifferentiableAt.mdifferentiableWithinAt
  have hd : MDifferentiableAt R I₀ c.symm (c x) := hi x
  have hs := (T.smooth_slice t).mdifferentiable (by simp) (c.symm (c x))
  apply holomorphic_parametrization K ha (hs.comp (c x) hd)
  intro v
  rw [mfderiv_comp (c x) hs hd]
  exact (congrArg (mfderiv I₀ I₀ (T.flow t) (c.symm (c x)))
    (inverse_chart_linear K ha hi x v)).trans (T.preserves_complex_structure K t _ _)

/-- Negative time gives the holomorphic inverse. -/
theorem biholomorphic_slice (ha : K.AtlasCompatible d) (hi : RealInverseCharts n d X)
    (t : ℝ) : ∃ e : X ≃ X, (∀ x, e x = T.flow t x) ∧
      MDifferentiable I₁ I₁ e ∧ MDifferentiable I₁ I₁ e.symm := by
  let e : X ≃ X :=
    { toFun := T.flow t
      invFun := T.flow (-t)
      left_inv := fun x => by rw [← T.add, neg_add_cancel, T.zero]
      right_inv := fun x => by rw [← T.add, add_neg_cancel, T.zero] }
  exact ⟨e, fun _ => rfl, T.holomorphic_slice K ha hi t,
    T.holomorphic_slice K ha hi (-t)⟩

end KahlerRigidity.ParallelTranslation
