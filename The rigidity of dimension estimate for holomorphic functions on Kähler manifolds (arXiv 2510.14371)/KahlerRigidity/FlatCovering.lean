import KahlerRigidity.FlatCoveringInverse
import KahlerRigidity.FlatCoveringDeck

/-!
# The flat case at the threshold of Theorem 3.3

A complete flat Kähler metric satisfying the third dimension threshold
has a centered biholomorphic isometry from Euclidean space. There is no
covering-space assumption and no assumption on inverse charts.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Set Filter PoincareMT PoincareMT.RiemannianMetric
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity

section Holomorphic

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace (Fin n → ℂ) X] [ChartedSpace (Fin n → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 Y]

local notation "C" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ, Fin n → ℂ)

/-- The holomorphic inverse theorem for homeomorphisms of open subsets
of manifolds of the same complex dimension. -/
theorem holomorphic_inverse_of_openPartialHomeomorph {e : OpenPartialHomeomorph X Y}
    (he : MDifferentiableOn Iₙ Iₙ e e.source) {y : Y} (hy : y ∈ e.target) :
    MDifferentiableAt Iₙ Iₙ e.symm y := by
  let a := chartAt C (e.symm y)
  let b := chartAt C y
  let c := (a.symm.trans e).trans b
  have hb : y ∈ b.source := mem_chart_source _ _
  have hc : b y ∈ c.target := by
    refine ⟨b.map_source hb,?_⟩
    change b.symm (b y) ∈ (a.symm.trans e).target
    rw [b.left_inv hb]
    exact ⟨hy,mem_chart_source _ _⟩
  have hd : DifferentiableOn ℂ c c.source := by
    intro z hz
    have ha := mdifferentiableAt_atlas_symm (I := Iₙ) (e := a)
      (chart_mem_atlas _ _) hz.1.1
    have h₁ := (he _ hz.1.2).mdifferentiableAt (e.open_source.mem_nhds hz.1.2)
    have h₂ := mdifferentiableAt_atlas (I := Iₙ) (e := b) (chart_mem_atlas _ _) hz.2
    exact (h₂.comp z (h₁.comp z ha)).differentiableAt.differentiableWithinAt
  have ha : AnalyticOnNhd ℂ c c.source := by
    intro z hz
    refine analyticAt_pi_iff.mpr fun j => ?_
    let L : C →L[ℂ] ℂ := ContinuousLinearMap.proj j
    exact Liu.analytic_of_differentiableOn c.open_source
      (L.differentiable.comp_differentiableOn hd) z hz
  have h := CheegerColding.HolomorphicImage.differentiableAt_inverse_of_holomorphic ha hc
  refine mdifferentiableAt_iff_target.mpr ⟨e.symm.continuousAt hy, ?_⟩
  apply (mdifferentiableAt_iff_source_of_mem_source (mem_chart_source C y)).mpr
  exact (mdifferentiableAt_iff_differentiableAt.mpr h).mdifferentiableWithinAt

/-- A holomorphic homeomorphism in equal complex dimensions is biholomorphic. -/
theorem holomorphic_inverse_of_homeomorph {e : X ≃ₜ Y} (he : MDifferentiable Iₙ Iₙ e) :
    MDifferentiable Iₙ Iₙ e.symm := fun _ =>
  holomorphic_inverse_of_openPartialHomeomorph (e := e.toOpenPartialHomeomorph)
    he.mdifferentiableOn (mem_univ _)

end Holomorphic

namespace Liu.ParallelComplexStructure

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}
  (K : ParallelComplexStructure D) {p : X}

/-- Theorem 3.3 for an intrinsically flat complete Kähler manifold.
The possible affine deck symmetries are excluded by the dimension
bound above `N₃`. -/
theorem flat_at_of_zero_curvature_third
    (ha : K.AtlasCompatible n) (hdim : m = 2*n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hflat : ∀ x (u v w z : TangentSpace (𝓡 m) x), D.curvatureTensor x u v w z = 0)
    (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    SimplyConnectedSpace X ∧ FlatAt n p := by
  obtain ⟨P⟩ := K.exists_flat_parametrization ha hdim hc hflat p
  obtain ⟨E,hE⟩ := P.isometry hd hn hpos hsize
  let L := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).symm
  let e := L.toHomeomorph.trans E.toHomeomorph
  have he : MDifferentiable 𝓘(ℂ,Fin n → ℂ) 𝓘(ℂ,Fin n → ℂ) e := by
    change MDifferentiable _ _ (E ∘ L)
    rw [hE]
    exact P.hol.comp (mdifferentiable_iff_differentiable.mpr L.differentiable)
  have : ContractibleSpace X := E.toHomeomorph.symm.contractibleSpace
  exact ⟨inferInstance,E,(congrFun hE 0).trans P.base,he,holomorphic_inverse_of_homeomorph he⟩

/-- The flat branch of Theorem 1.6 at the second threshold. -/
theorem flat_at_of_zero_curvature
    (ha : K.AtlasCompatible n) (hdim : m = 2*n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hflat : ∀ x (u v w z : TangentSpace (𝓡 m) x), D.curvatureTensor x u v w z = 0)
    (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : N₂ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    SimplyConnectedSpace X ∧ FlatAt n p :=
  K.flat_at_of_zero_curvature_third ha hdim hc hd hflat hn hpos
    ((Nat.add_le_add_right (third_le_second hn hpos) 1).trans hsize)

end Liu.ParallelComplexStructure

end KahlerRigidity
