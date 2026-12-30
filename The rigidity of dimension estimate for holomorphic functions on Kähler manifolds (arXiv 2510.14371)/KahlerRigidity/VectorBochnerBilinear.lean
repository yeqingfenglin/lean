import KahlerRigidity.VectorBochnerSmooth

/-! # Pointwise bilinearity of the covariant derivative -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => EuclideanSpace ℝ (Fin m)
local notation "TX" => TangentSpace (𝓡 m)
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
local notation "IT" => ((𝓡 m).prod 𝓘(ℝ, H))

variable {V W A : (y : X) → TangentSpace (𝓡 m) y} {θ : X → ℝ} {x : X}


private theorem nabla_linear_0 (hV : ContMDiff Iᵣ IT ∞ (T% V)) (x : X)
    (b c : TX x) : ∃ L : TX x →ₗ[ℝ] ℝ, ∀ a, g.inner x (nabla K V x a b) c = L a := by
  obtain ⟨M,hM⟩ := (D.covariantTensorDerivative_isSmooth (form_smooth K hV)).1 x
  refine ⟨M.toLinearMap ![0,b,c] 0,fun a => ?_⟩
  have he : Function.update ![0,b,c] (0 : Fin 3) a = ![a,b,c] := by
    funext j
    fin_cases j <;> rfl
  exact (nabla_inner K hV x _ _ _).trans ((hM _).trans (congrArg M he.symm))

private theorem nabla_linear_1 (hV : ContMDiff Iᵣ IT ∞ (T% V)) (x : X)
    (b c : TX x) : ∃ L : TX x →ₗ[ℝ] ℝ, ∀ a, g.inner x (nabla K V x b a) c = L a := by
  obtain ⟨M,hM⟩ := (D.covariantTensorDerivative_isSmooth (form_smooth K hV)).1 x
  refine ⟨M.toLinearMap ![b,0,c] 1,fun a => ?_⟩
  have he : Function.update ![b,0,c] (1 : Fin 3) a = ![b,a,c] := by
    funext j
    fin_cases j <;> rfl
  exact (nabla_inner K hV x _ _ _).trans ((hM _).trans (congrArg M he.symm))

def nablaBilinear (hV : ContMDiff Iᵣ IT ∞ (T% V)) (x : X) :
    TX x →ₗ[ℝ] TX x →ₗ[ℝ] TX x := by
  refine LinearMap.mk₂ ℝ (nabla K V x) ?_ ?_ ?_ ?_
  · intro a a' b
    apply (g.inner_isInvertible x).injective
    ext c
    obtain ⟨L,hL⟩ := nabla_linear_0 K hV x b c
    simp only [map_add,add_apply,hL]
  · intro r a b
    apply (g.inner_isInvertible x).injective
    ext c
    obtain ⟨L,hL⟩ := nabla_linear_0 K hV x b c
    simp only [map_smul,smul_apply,hL]
  · intro b a a'
    apply (g.inner_isInvertible x).injective
    ext c
    obtain ⟨L,hL⟩ := nabla_linear_1 K hV x b c
    simp only [map_add,add_apply,hL]
  · intro r b a
    apply (g.inner_isInvertible x).injective
    ext c
    obtain ⟨L,hL⟩ := nabla_linear_1 K hV x b c
    simp only [map_smul,smul_apply,hL]

theorem nablaBilinear_apply (hV : ContMDiff Iᵣ IT ∞ (T% V)) (x : X) (a b : TX x) :
    nablaBilinear K hV x a b = nabla K V x a b := rfl

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
