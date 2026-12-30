import KahlerRigidity.HolomorphicFlowSplitting
import KahlerRigidity.HolomorphicFlowLevel
import KahlerRigidity.InverseCharts

/-!
# Biholomorphic metric product attached to a linear growth function

Take the horizontal factor to be the actual fiber. Its atlas comes from
the defining holomorphic function and its transverse holomorphic lines.
The metric on the fiber is the subspace metric.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open PoincareMT PoincareMT.RiemannianMetric Set
open scoped Manifold ContDiff Topology Bundle ENNReal

namespace KahlerRigidity.Liu.ParallelComplexStructure

open CheegerColding ParallelTranslation

variable {m n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X] [NoncompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X} {f : X → ℂ}


local notation "Iₙ" => 𝓘(ℂ, Fin n → ℂ)
local notation "Iℂ" => 𝓘(ℂ, ℂ)


variable {r : ℕ}

local notation "Iᵣ" => 𝓘(ℂ, Fin r → ℂ)

/-- A nonconstant linear growth function on an ambient manifold with
full-rank real coordinate differentials splits off a holomorphic line.
Both directions of the product equivalence are holomorphic. -/
theorem linear_biholomorphic_product
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n) (hn : n = r+1)
    (hs : ∀ q : X, Function.Surjective
      (mvfderiv (𝓡 (m+1)) (chartAt (Fin n → ℂ) q) q))
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hf : f ∈ O n p 1)
    (hne : ∃ q, f q ≠ f p) :
    ∃ c : ℝ, 0 < c ∧ ∃ e : ({x : X // f x = f p} × ℂ) ≃ X,
      (∀ x, e (x,0) = x.val) ∧
      (∀ x z, (c : ℂ) * (f (e (x,z)) - f p) = z) ∧
      (∀ x y z w, dist (e (x,z)) (e (y,w))^2 = dist x y^2 + dist z w^2) ∧
      ∃ a : ChartedSpace (Fin r → ℂ) {x : X // f x = f p}, letI := a
        IsManifold Iᵣ 1 {x : X // f x = f p} ∧
        MDifferentiable ((Iᵣ).prod Iℂ) Iₙ e ∧
        MDifferentiable Iₙ ((Iᵣ).prod Iℂ) e.symm := by
  obtain ⟨c,hc',e,h₀,h₁,hdist,hlines,he⟩ :=
    K.linear_holomorphic_splitting ha hdim hc hd hb hf hne
  obtain ⟨A,hA,hh,hi⟩ := he (realInverseCharts_of_surjective K ha hdim hs)
  let Y := {x : X // f x = f p}
  let B : X → ℂ := fun x => (c : ℂ) * (f x - f p)
  have hB : MDifferentiable Iₙ Iℂ B :=
    mdifferentiable_const.mul (hf.1.sub mdifferentiable_const)
  have hP (x : X) : f x = f p ↔ B x = 0 := by
    simp [B, hc'.ne', sub_eq_zero]
  obtain ⟨a,hm,hval,hsub⟩ := HolomorphicLevel.atlas_of_sections hn B hB
    (P := fun x => f x = f p) hP
    (fun x => ⟨fun z => e (x,z), hlines x, h₀ x, h₁ x⟩)
  let _ : ChartedSpace (Fin r → ℂ) Y := a
  refine ⟨c,hc',e,h₀,h₁,hdist,a,hm,?_,?_⟩
  · have hq : MDifferentiable ((Iᵣ).prod Iℂ) ((Iₙ).prod Iℂ)
        (fun p : Y × ℂ => (p.1.val,p.2)) :=
      (hval.comp mdifferentiable_fst).prodMk mdifferentiable_snd
    have hE : (e : Y × ℂ → X) = A ∘ (fun p : Y × ℂ => (p.1.val,p.2)) :=
      funext fun p => (hA p.1 p.2).symm
    rw [hE]
    exact hh.comp hq
  · have hf₁ : MDifferentiable Iₙ Iᵣ (fun x => (e.symm x).1) :=
      hsub _ (mdifferentiable_fst.comp hi)
    have hf₂ : MDifferentiable Iₙ Iℂ (fun x => (e.symm x).2) :=
      by
        have hsnd := mdifferentiable_snd.comp hi
        exact hsnd
    exact hf₁.prodMk hf₂

end KahlerRigidity.Liu.ParallelComplexStructure
