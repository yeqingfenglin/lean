import KahlerRigidity.NullTangent
import KahlerRigidity.DirectionalJets
import KahlerRigidity.HolomorphicFlowProduct

/-!
# Spanning by zero holomorphic sectional curvature directions

For a prescribed proper subspace, use the jet count to choose an
extremal whose leading form restricts to zero there. Rescaled maximum
points give a direction where the norm of that form is strictly positive.
The strict radial comparison forces zero holomorphic sectional curvature
in this direction. This also rules out a singular coordinate differential.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open PoincareMT PoincareMT.RiemannianMetric Filter Set
open scoped Manifold Topology ContDiff Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {p : X}

section Tangent

variable [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "C" => (Fin n → ℂ)
local notation "T" => TangentSpace (𝓡 m)

/-- A zero curvature complex line escapes every prescribed proper
complex subspace of the chart directions. -/
theorem null_direction_outside
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : N₂ n d + 1 ≤ Module.finrank ℂ (O n p d))
    (q : X) (V : Submodule ℂ C) (hV : V ≠ ⊤) :
    ∃ u : T q, u ≠ 0 ∧ D.sectionalCurvature q u (K.J q u) = 0 ∧
      mvfderiv (𝓡 m) (chartAt C q) q u ∉ V := by
  obtain ⟨f,hf,hg,ho,he,hzero⟩ :=
    K.extremal_avoiding_subspace ha hc hd hb hn hpos hsize q V hV
  obtain ⟨hC,hbd,hs⟩ := K.extremal_sphere ha hc hd hb hpos q f hf hg ho he
  obtain ⟨u,x,r,hu,_,hκ,hx,hr,hm,hv⟩ :=
    K.null_tangent_of_power_bound ha hc hd hb f.property hpos hC hbd (fun s h => (hs s h).2)
  refine ⟨u,hu,hκ,fun h => ?_⟩
  have hnorm := (K.coordinates ha hd q).leading_norm f ho hx hr hm
    (hv (chartAt C q) (ha q).1)
  rw [hzero _ h, norm_zero] at hnorm
  exact hC.ne hnorm

/-- At every point the zero sectional directions span the full complex
coordinate space, even for higher growth orders. -/
theorem null_chart_span
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : N₂ n d + 1 ≤ Module.finrank ℂ (O n p d)) (q : X) :
    Submodule.span ℂ ((mvfderiv (𝓡 m) (chartAt C q) q) ''
      {u : T q | u ≠ 0 ∧ D.sectionalCurvature q u (K.J q u) = 0}) = ⊤ := by
  by_contra h
  obtain ⟨u,hu,hκ,hv⟩ := K.null_direction_outside ha hc hd hb hn hpos hsize q _ h
  exact hv (Submodule.subset_span ⟨u,⟨hu,hκ⟩,rfl⟩)

/-- Full rank is a consequence of the first threshold. Smoothness of
the inverse charts is not an input to the dimension argument. -/
theorem chart_surjective_of_threshold
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : N₂ n d + 1 ≤ Module.finrank ℂ (O n p d)) (q : X) :
    Function.Surjective (mvfderiv (𝓡 m) (chartAt C q) q) := by
  let L := mvfderiv (𝓡 m) (chartAt C q) q
  let V : Submodule ℂ C := {
    carrier := Set.range L
    zero_mem' := ⟨0,map_zero L⟩
    add_mem' := by
      rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
      exact ⟨u+v,map_add L _ _⟩
    smul_mem' := by
      rintro a _ ⟨v,rfl⟩
      refine ⟨a.re • v + a.im • K.J q v,?_⟩
      have hJ : L (K.J q v) = Complex.I • L v := (ha q).2 v
      conv_rhs => rw [← Complex.re_add_im a,add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
      rw [map_add,map_smul,map_smul,hJ] }
  have hV : V = ⊤ := by
    by_contra h
    obtain ⟨u,_,_,hu⟩ := K.null_direction_outside ha hc hd hb hn hpos hsize q V h
    exact hu ⟨u,rfl⟩
  intro y
  change y ∈ V
  rw [hV]
  exact Submodule.mem_top

end Tangent

section Product

variable
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {f : X → ℂ}


local notation "Iₙ" => 𝓘(ℂ, Fin n → ℂ)
local notation "Iℂ" => 𝓘(ℂ, ℂ)


variable {r : ℕ}

local notation "Iᵣ" => 𝓘(ℂ, Fin r → ℂ)

/-- A single nonconstant linear growth function gives a biholomorphic
isometric product at the first threshold, of any positive order. -/
theorem biholomorphic_product_of_threshold
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n) (hn : n = r+1)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hpos : 1 ≤ d)
    (hsize : N₂ n d + 1 ≤ Module.finrank ℂ (O n p d)) (hf : f ∈ O n p 1)
    (hne : ∃ q, f q ≠ f p) :
    ∃ c : ℝ, 0 < c ∧ ∃ e : ({x : X // f x = f p} × ℂ) ≃ X,
      (∀ x, e (x,0) = x.val) ∧
      (∀ x z, (c : ℂ) * (f (e (x,z)) - f p) = z) ∧
      (∀ x y z w, dist (e (x,z)) (e (y,w))^2 = dist x y^2 + dist z w^2) ∧
      ∃ a : ChartedSpace (Fin r → ℂ) {x : X // f x = f p}, letI := a
        IsManifold Iᵣ 1 {x : X // f x = f p} ∧
        MDifferentiable ((Iᵣ).prod Iℂ) Iₙ e ∧
        MDifferentiable Iₙ ((Iᵣ).prod Iℂ) e.symm := by
  have hp : 1 ≤ n := by omega
  let _ := noncompact_of_threshold (p := p) (n := n) (d := d)
    ((Nat.add_le_add_right (third_le_second hp hpos) 1).trans hsize)
  exact K.linear_biholomorphic_product ha hdim hn
    (K.chart_surjective_of_threshold ha hc hd hb hp hpos hsize) hc hd hb hf hne

end Product
end KahlerRigidity.Liu.ParallelComplexStructure
