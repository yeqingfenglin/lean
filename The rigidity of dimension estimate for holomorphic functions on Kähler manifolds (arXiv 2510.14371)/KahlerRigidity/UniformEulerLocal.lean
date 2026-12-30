import KahlerRigidity.UniformEulerApprox
import KahlerRigidity.UniformDerivation

/-!
# From a tangent approximation to a finite product rule

The differential in a holomorphic chart is a derivation at each point.
Using the field at radius twice the test radius puts every maximizing
point for the closed ball inside its domain of approximation.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open PoincareMT Set Metric Filter Real
open scoped Manifold ContDiff Topology

namespace KahlerRigidity.UniformEuler

open CheegerColding Liu Liu.GrowthApproximation UniformDerivation

variable {X : Type*} [MetricSpace X]
  {A : Subalgebra ℂ (X → ℂ)} {p : X} {f : X → ℂ} {d : ℕ} {α β : ℝ}
  {L : Module.End ℂ (X → ℂ)}

variable {m n : ℕ}
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 (m+1)
local notation "E" => (Fin n → ℂ)

theorem rule_of_tangent (ha : K.AtlasCompatible n)
    (ht : ∀ x, ∃ v : TangentSpace Iᵣ x,
      ∀ f ∈ O n p d, L f x = mvfderiv Iᵣ f x v) :
    Rule (holomorphicAlgebra n) p d L := by
  intro f hf h hh hfh
  funext x
  obtain ⟨v,hv⟩ := ht x
  let c := chartAt E x
  have hx : x ∈ c.source := mem_chart_source _ _
  have he (u : X → ℂ) (hu : u ∈ O n p d) :
      L u x = fderiv ℂ (u ∘ c.symm) (c x) (mvfderiv Iᵣ c x v) :=
    (hv _ hu).trans (K.growth_chart_derivative ha (p:=p) ⟨d,hu⟩ x v)
  rw [he _ hfh,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,he _ hf,he _ hh]
  have h₁ : DifferentiableAt ℂ (f ∘ c.symm) (c x) :=
    (analytic_chart x (hol (n:=n) (p:=p) ⟨d,hf⟩)).differentiableAt
  have h₂ : DifferentiableAt ℂ (h ∘ c.symm) (c x) :=
    (analytic_chart x (hol (n:=n) (p:=p) ⟨d,hh⟩)).differentiableAt
  rw [show (f*h) ∘ c.symm = (f ∘ c.symm) * (h ∘ c.symm) from rfl,
    fderiv_mul h₁ h₂,add_apply,smul_apply,
    smul_apply,smul_eq_mul,smul_eq_mul,
    Function.comp_apply,Function.comp_apply,c.left_inv hx]
  ring

theorem approximate_of_local [ProperSpace X] (ha : K.AtlasCompatible n)
    (ht : ThreeCircle p (holomorphicAlgebra n)) (h : LocalEuler m n p)
    (S : GrowthSplitting (holomorphicAlgebra n) p d) : Approximate S := by
  classical
  intro η hη
  let A := holomorphicAlgebra n (X:=X)
  let ε := η / (2:ℝ)^(d:ℝ)
  have hε : 0 < ε := by unfold ε; positivity
  have hc : ∀ f ∈ A, Continuous f := fun _ hf => MDifferentiable.continuous hf
  have ht' : Tendsto (fun R : ℝ => 2*R) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2)
  obtain ⟨r,hr⟩ := eventually_atTop.mp (ht'.eventually (h d S ε hε))
  choose! U hu hv hb using hr
  refine ⟨U,?_⟩
  filter_upwards [eventually_ge_atTop r,eventually_gt_atTop (0:ℝ)] with R hR hR₀
  refine ⟨rule_of_tangent K ha (hv R hR),hu R hR,fun a ha f hf => ?_⟩
  have hf' := S.space_le_realGrowth ha hf
  have hd := hc _ (A.sub_mem (hu R hR f (S.le a ha hf)) (A.smul_mem hf'.1 (a:ℂ)))
  obtain ⟨x,hx,hx'⟩ := (maxModulus_spec p hd hR₀).1
  have hball : x ∈ ball p (2*R) := by rw [mem_ball,dist_comm]; linarith
  have hh := realGrowth_ratio ht hc (S.nonneg a ha) hf' hR₀ (by norm_num : (1:ℝ) ≤ 2)
  have hl := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (S.bounded _ ha)
  have hl' := mul_le_mul_of_nonneg_right hl (modulus_nonneg p (hc _ hf'.1) hR₀)
  rw [hx']
  refine (hb R hR a ha f hf x hball).trans ?_
  apply (mul_le_mul_of_nonneg_left (hh.trans hl') hε.le).trans_eq
  unfold ε
  rw [←mul_assoc,div_mul_cancel₀ _ (by positivity)]

end KahlerRigidity.UniformEuler
