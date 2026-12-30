import KahlerRigidity.UniformDerivationRelation

/-!
# Tangency of a growth-preserving derivation

Use a polynomial-growth regular tuple at the prescribed point and solve
for the chart vector. It differentiates any further function on a dense
set by simplicity of its algebraic relation, hence also at the point.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Set Module

namespace KahlerRigidity.UniformDerivation

open scoped Manifold Topology
open CheegerColding

variable {X : Type*} [MetricSpace X] {n : ℕ} [ChartedSpace (Fin n → ℂ) X]
  {p : X} {L T : Module.End ℂ (X → ℂ)}

open Filter HolomorphicImage
open private regular_iff jac_ne_zero_iff from KahlerRigidity.CheegerColding.HolomorphicImageCritical

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ, E)
local notation "JC" => 𝓘(ℂ, ℂ)

theorem Preserving.chart_rule (hT : Preserving n p T) (q : X) {y : X}
    (hy : y ∈ (chartAt E q).source) (w : E) :
    PointRule n p y (fun f => T f y - fderiv ℂ (f ∘ (chartAt E q).symm)
      (chartAt E q y) w) := by
  let c := chartAt E q
  have hd (f : X → ℂ) (hf : f ∈ polys n p) :
      DifferentiableAt ℂ (f ∘ c.symm) (c y) :=
    (((hol hf) _).comp _ (mdifferentiableAt_atlas_symm (I := Iₙ)
      (e := c) (chart_mem_atlas _ _) (c.map_source hy))).differentiableAt
  constructor
  · intro a
    simp only [hT.constant a, Pi.zero_apply, Function.comp_def, fderiv_const_apply,
      zero_apply,sub_zero]
  · intro f hf g hg
    change T (f+g) y - fderiv ℂ ((f ∘ c.symm) + (g ∘ c.symm)) (c y) w = _
    rw [map_add,Pi.add_apply,fderiv_add (hd f hf) (hd g hg),add_apply]
    abel
  · intro f hf g hg
    change T (f*g) y - fderiv ℂ ((f ∘ c.symm) * (g ∘ c.symm)) (c y) w = _
    rw [hT.mul f hf g hg,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,fderiv_mul (hd f hf) (hd g hg),
      add_apply,smul_apply,
      smul_apply,smul_eq_mul,smul_eq_mul,Function.comp_apply,
      Function.comp_apply,c.left_inv hy]
    ring

variable [ConnectedSpace X]

theorem Preserving.chart_vector (hT : Preserving n p T)
    (hfin : ∀ l : ℕ, FiniteDimensional ℂ (O n p l))
    (hbound : ∀ l : ℕ, Module.finrank ℂ (O n p l) ≤ N₁ n l)
    {e : ℕ} {F : X → E} (hF : ∀ j, (fun x => F x j) ∈ O n p e)
    {q : X} (hreg : q ∈ regular F) :
    ∃ w : E, ∀ f ∈ polys n p, T f q = fderiv ℂ (f ∘ (chartAt E q).symm) (chartAt E q q) w := by
  let c := chartAt E q
  have hq : q ∈ c.source := mem_chart_source _ _
  let M := fun y => fderiv ℂ (F ∘ c.symm) (c y)
  let A := fun y i => T (fun x => F x i) y
  let w := fun y => (M y).inverse (A y)
  have he := differentiable_of_coordinates hF
  have hi (y : X) (hy : y ∈ c.source) (hr : y ∈ regular F) : (M y).IsInvertible :=
    jac_ne_zero_iff.mp ((regular_iff he q hy).mp hr)
  have hM : ContinuousAt M q :=
    (analytic_in_chart he q _ (c.map_source hq)).fderiv.continuousAt.comp (c.continuousAt hq)
  have hA : Continuous A := continuous_pi fun i =>
    (hol (n:=n) (p:=p) ⟨e,hT.maps e _ (hF i)⟩).continuous
  have hw : ContinuousAt w q :=
    (((hi q hq hreg).contDiffAt_map_inverse (n:=1)).continuousAt.comp hM).clm_apply hA.continuousAt
  let δ := fun y (f : X → ℂ) => T f y - fderiv ℂ (f ∘ c.symm) (c y) (w y)
  have hz (y : X) (hy : y ∈ c.source) (hr : y ∈ regular F) (i : Fin n) :
      δ y (fun x => F x i) = 0 := by
    have hdiff := (analytic_in_chart he q _ (c.map_source hy)).differentiableAt
    change A y i - fderiv ℂ (fun z => (F ∘ c.symm) z i) (c y) (w y) = 0
    rw [fderiv_apply hdiff i, ContinuousLinearMap.comp_apply]
    exact sub_eq_zero.mpr (congrFun ((hi y hy hr).self_apply_inverse (A y)) i).symm
  refine ⟨w q,fun f hf => sub_eq_zero.mp ?_⟩
  change δ q f = 0
  have hcont : ContinuousAt (fun y => δ y f) q :=
    (hol (hT.polynomial _ hf)).continuous.continuousAt.sub
      (((Liu.analytic_chart q (hol hf)).fderiv.continuousAt.comp (c.continuousAt hq)).clm_apply hw)
  obtain ⟨r,P,hP,hdense⟩ :=
    simple_relation_of_regular hF ⟨q,hreg⟩ hfin hbound hf
  by_contra hn
  have hgood : ∀ᶠ y in 𝓝 q, y ∈ c.source ∧ y ∈ regular F ∧ δ y f ≠ 0 :=
    (c.open_source.eventually_mem hq).and
      (((regular_open he).eventually_mem hreg).and (hcont.eventually (eventually_ne_nhds hn)))
  obtain ⟨y,hne,hy,hr,hδ⟩ := hdense.inter_nhds_nonempty hgood
  have hd : PointRule n p y (δ y) := hT.chart_rule q hy (w y)
  exact hδ (hd.annihilate (fun i => ⟨e,hF i⟩) hf (hz y hy hr) hP hne)


end KahlerRigidity.UniformDerivation
