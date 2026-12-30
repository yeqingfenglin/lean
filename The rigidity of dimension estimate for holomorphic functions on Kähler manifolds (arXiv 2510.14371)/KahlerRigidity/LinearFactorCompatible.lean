import KahlerRigidity.LinearFactorComplex

/-!
# Compatibility of the induced metric and complex atlas

A holomorphic function on an open part of the fiber extends locally
by composing with the holomorphic retraction. Applying the ambient
compatibility and restricting along the smooth inclusion gives the
Cauchy–Riemann relation for the induced complex structure.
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

variable {d r : ℕ} [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X]
    [ChartedSpace (Fin r → ℂ) Z] [IsManifold 𝓘(ℂ, Fin r → ℂ) 1 Z]
    (K : ParallelComplexStructure D) (D' : LeviCivitaData S.metricZ)

local notation "J₀" => 𝓘(ℂ, Fin d → ℂ)
local notation "J₁" => 𝓘(ℂ, Fin r → ℂ)
local notation "Jℂ" => 𝓘(ℂ, ℂ)

omit [IsManifold 𝓘(ℂ, Fin r → ℂ) 1 Z] in
theorem smooth_and_linear_on (ha : K.AtlasCompatible d)
    (hJ : S.Conjugate K) (hp : MDifferentiable J₀ J₁ S.proj)
    {U : Set Z} (ho : IsOpen U) {f : Z → ℂ} (hf : MDifferentiableOn J₁ Jℂ f U)
    {x : Z} (hx : x ∈ U) :
    ContMDiffAt I₁ Iℂ ∞ f x ∧
      ∀ w, mvfderiv I₁ f x (S.J K x w) = Complex.I * mvfderiv I₁ f x w := by
  obtain ⟨hs,hl⟩ := K.smooth_and_linear_on ha (ho.preimage hp.continuous)
    (hf.comp hp.mdifferentiableOn (fun y hy => hy : MapsTo S.proj (S.proj ⁻¹' U) U))
  have hsub : S.incl x ∈ S.proj ⁻¹' U := by simpa
  have hd := hs.contMDiffAt ((ho.preimage hp.continuous).mem_nhds hsub)
  have he : f = (f ∘ S.proj) ∘ S.incl := funext fun y => by simp
  have hc (v : TangentSpace I₁ x) :
      mvfderiv I₁ f x v =
      mvfderiv I₀ (f ∘ S.proj) (S.incl x) (mfderiv I₁ I₀ S.incl x v) := by
    conv_lhs => rw [he]
    unfold mvfderiv
    rw [mfderiv_comp x (hd.mdifferentiableAt (by simp))
      (S.smooth_incl.mdifferentiable (by simp) x)]
    rfl
  refine ⟨he.symm ▸ hd.comp x (S.smooth_incl x), ?_⟩
  intro w
  rw [hc,hc,S.incl_J K hJ,hl _ hsub]

/-- Holomorphic charts are smooth and their real differentials
intertwine the induced complex structure with multiplication by i. -/
theorem compatible (ha : K.AtlasCompatible d)
    (hJ : S.Conjugate K) (hp : MDifferentiable J₀ J₁ S.proj) :
    (S.structureJ K D' hJ).AtlasCompatible r := by
  intro x
  let c := chartAt (Fin r → ℂ) x
  have hx : x ∈ c.source := mem_chart_source _ _
  have h (i : Fin r) : ContMDiffAt I₁ Iℂ ∞ (fun y => c y i) x ∧
      ∀ v, mvfderiv I₁ (fun y => c y i) x (S.J K x v) =
        Complex.I * mvfderiv I₁ (fun y => c y i) x v := by
    apply S.smooth_and_linear_on K ha hJ hp c.open_source _ hx
    intro y hy
    let L : (Fin r → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    exact (L.differentiableAt.mdifferentiableAt.comp y
      (mdifferentiableAt_atlas (I:=J₁) (e:=c) (chart_mem_atlas _ _) hy)).mdifferentiableWithinAt
  have hc : ContMDiffAt I₁ 𝓘(ℝ, Fin r → ℂ) ∞ c x :=
    contMDiffAt_pi_space.mpr (fun i => (h i).1)
  refine ⟨hc,?_⟩
  intro w
  funext i
  let L : (Fin r → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have he (v : TangentSpace I₁ x) :
      mvfderiv I₁ (fun y => c y i) x v = mvfderiv I₁ c x v i := by
    change mvfderiv I₁ (L ∘ c) x v = _
    unfold mvfderiv
    rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt (hc.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv,ContinuousLinearMap.fderiv]
    rfl
  have hi := (h i).2 w
  rw [he,he] at hi
  exact hi

end KahlerRigidity.LinearFactor.Frame
