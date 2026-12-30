import KahlerRigidity.HighGrowthJets
import KahlerRigidity.FiniteFibersRegular

/-!
# Polynomial-growth coordinates at every point

Real first jets of a complex coordinate chart determine the entire
linear map at its center. In particular, the choice of a regular
tuple can be adapted to each point of the manifold.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding UniformWeight

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ, E)


local notation "JC" => 𝓘(ℂ, ℂ)

open Jacobian HolomorphicImage

omit [ConnectedSpace X] in
theorem holomorphic_pi {F : X → E}
    (hf : ∀ i, MDifferentiable Iₙ JC (fun x => F x i)) :
    MDifferentiable Iₙ Iₙ F := by
  intro q
  let e := chartAt E q
  have he : q ∈ e.source := mem_chart_source _ _
  have hm := mdifferentiableAt_atlas_symm (I := Iₙ) (e := e)
    (chart_mem_atlas _ _) (e.map_source he)
  apply (mdifferentiableAt_iff_source_of_mem_source he).mpr
  apply MDifferentiableAt.mdifferentiableWithinAt
  suffices DifferentiableAt ℂ (F ∘ e.symm) (e q) from this.mdifferentiableAt
  exact differentiableAt_pi.mpr fun i => ((hf i _).comp _ hm).differentiableAt

omit [ConnectedSpace X] [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
    [IsManifold (𝓡 (m+1)) ∞ X] in
theorem tuple_mvfderiv {F : X → E} {x : X} (hf : ContMDiffAt Iᵣ 𝓘(ℝ,E) ∞ F x)
    (i : Fin n) (v : TangentSpace Iᵣ x) :
    mvfderiv Iᵣ (fun y => F y i) x v = mvfderiv Iᵣ F x v i := by
  let P : E →L[ℝ] ℂ := ContinuousLinearMap.proj i
  change mvfderiv Iᵣ (P ∘ F) x v = P (mvfderiv Iᵣ F x v)
  have hP : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) P (F x) := P.differentiableAt.mdifferentiableAt
  unfold mvfderiv
  rw [mfderiv_comp _ hP (hf.mdifferentiableAt (by simp))]
  simp only [ContinuousLinearMap.comp_apply,mfderiv_eq_fderiv,ContinuousLinearMap.fderiv]
  rfl

theorem coordinates_of_control
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hctrl : K.JetControl n p)
    (q : X) :
    ∃ (e : ℕ) (F : X → E), (∀ i, (fun x => F x i) ∈ O n p e) ∧
      MDifferentiable Iₙ Iₙ F ∧ q ∈ regular F ∧
      F q = chartAt E q q ∧ mvfderiv Iᵣ F q = mvfderiv Iᵣ (chartAt E q) q := by
  let c := chartAt E q
  have hq : q ∈ c.source := mem_chart_source _ _
  have hc₁ : MDifferentiableOn Iₙ Iₙ c c.source := (mdifferentiable_chart (I:=Iₙ) q).1
  have hc₂ (i : Fin n) : MDifferentiableOn Iₙ JC (fun x => c x i) c.source :=
    (differentiable_apply i).mdifferentiable.comp_mdifferentiableOn hc₁
  choose e h hh hjet using fun i =>
    K.jets_of_control ha hdim hc hd hb hctrl (finite_singleton q)
      c.open_source (singleton_subset_iff.mpr hq) (hc₂ i)
  let F := fun x i => h i x
  have hhol (i : Fin n) : MDifferentiable Iₙ JC (h i) := (hh i).1
  have hF := holomorphic_pi (F := F) hhol
  have ht : HolomorphicTuple K F := fun i => K.smooth_and_linear ha (hhol i)
  have hreal : ContMDiffAt Iᵣ 𝓘(ℝ,E) ∞ c q :=
    contMDiffAt_pi_space.mpr fun i =>
      (K.smooth_and_linear_on ha c.open_source (hc₂ i)).1.contMDiffAt
        (c.open_source.mem_nhds hq)
  have hder : mvfderiv Iᵣ F q = mvfderiv Iᵣ c q := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [← column_eq K ht]
    funext i
    change mvfderiv Iᵣ (h i) q v = _
    rw [(hjet i q (mem_singleton _)).2,tuple_mvfderiv hreal]
  have hr : Nondegenerate (m+1) F q := by
    intro v hv
    rw [column_eq K ht,hder]
    intro h₀
    exact hv ((K.bijective_chartAt_mvfderiv ha hdim q hq).1
      (h₀.trans (map_zero _).symm))
  have hpos := (jacSq_pos_iff_rank K ht hdim q).mpr hr
  have hreg : q ∈ regular F := by
    by_contra hn
    exact hpos.ne' (jacSq_zero_of_not_regular K ha hdim ht hF hn)
  refine ⟨Finset.univ.sup e,F,fun i => ?_,hF,hreg,?_,hder⟩
  · exact growth_mono (Finset.le_sup (f := e) (Finset.mem_univ i)) (hh i)
  · exact funext fun i => (hjet i q (mem_singleton _)).1

theorem high_growth_coordinates_at
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d))
    (q : X) :
    ∃ (e : ℕ) (F : X → E), (∀ i, (fun x => F x i) ∈ O n p e) ∧
      MDifferentiable Iₙ Iₙ F ∧ q ∈ regular F ∧
      F q = chartAt E q q ∧ mvfderiv Iᵣ F q = mvfderiv Iᵣ (chartAt E q) q :=
  K.coordinates_of_control ha hdim hc hd hb
    (K.jet_control_of_threshold ha hdim hc hd hb hsize) q

end KahlerRigidity.Liu.ParallelComplexStructure
