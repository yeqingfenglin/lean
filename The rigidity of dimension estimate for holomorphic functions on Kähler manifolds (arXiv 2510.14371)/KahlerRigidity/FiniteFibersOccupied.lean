import KahlerRigidity.FiniteFibersMass
import KahlerRigidity.FiniteFibersVolume
import KahlerRigidity.HighGrowthFibers

/-!
# Almost-everywhere coverage of occupied regular branches

The Piola identity and change of variables show that an open part of a
sheet cannot terminate at a set of positive volume in a connected chart.
Only the polynomial divisor and the requirement of meeting the branch
are imposed on the chart.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open Set Filter MeasureTheory Metric PoincareMT
open scoped ContDiff Topology Manifold Bundle

namespace KahlerRigidity

namespace CheegerColding.GrowthFieldGenerators

variable {n d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {p : X} (B : GrowthFieldGenerators n d p)
local notation "E" => (Fin n → ℂ)

def graphLift (x : X) : B.affine := ⟨B.graphMap x,B.graphMap_mem_affine x⟩

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem graphLift_continuous : Continuous B.graphLift :=
  B.graphMap_continuous.subtype_mk _

def occupied (e : OpenPartialHomeomorph B.affine E) : Set E :=
  B.f '' (B.graphLift ⁻¹' e.source ∩ HolomorphicImage.regular B.f)

theorem occupied_open (e : OpenPartialHomeomorph B.affine E) : IsOpen (B.occupied e) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  have hf := differentiable_of_coordinates B.coordinates
  exact HolomorphicImage.image_mem_nhds hf hx.2
    (((e.open_source.preimage B.graphLift_continuous).inter
      (HolomorphicImage.regular_open hf)).mem_nhds hx)

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem sheet_closed (e : OpenPartialHomeomorph B.affine E) (he : B.affineProjection = e)
    (x : X) (hx : x ∉ B.graphLift ⁻¹' e.source) (ht : B.f x ∈ e.target) :
    ∀ᶠ y in 𝓝 x, y ∉ B.graphLift ⁻¹' e.source := by
  have hf : Continuous B.f := continuous_fst.comp B.graphMap_continuous
  have hc := (e.symm.continuousAt ht).comp (hf.continuousAt (x := x))
  have hne : B.graphLift x ≠ e.symm (B.f x) := by
    intro h
    apply hx
    change B.graphLift x ∈ e.source
    rw [h]
    exact e.map_target ht
  filter_upwards [(B.graphLift_continuous.continuousAt.prodMk_nhds hc).eventually
    (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds hne)] with y hy
  intro h
  have hp : B.f y = e (B.graphLift y) := by rw [← he]; rfl
  apply hy
  rw [Function.comp_apply,hp,e.left_inv h]

theorem sheet_inj (M : B.Equations)
    (h : ∀ x, x ∈ HolomorphicImage.regular B.f → B.Interpolates x)
    (e : OpenPartialHomeomorph B.affine E) (he : B.affineProjection = e)
    (ht : ∀ z ∈ e.target, MvPolynomial.eval z M.Q ≠ 0) :
    InjOn B.f (B.graphLift ⁻¹' e.source ∩ HolomorphicImage.regular B.f) := by
  have hm (x) (hx : x ∈ B.graphLift ⁻¹' e.source ∩ HolomorphicImage.regular B.f) :
      x ∈ M.good := by
    have hk := e.map_source (show B.graphLift x ∈ e.source from hx.1)
    rw [← he] at hk
    exact ⟨hx.2,ht _ hk⟩
  intro x hx y hy hxy
  have hxy' : B.graphLift x = B.graphLift y := e.injOn hx.1 hy.1 (by rw [← he]; exact hxy)
  exact congrArg Subtype.val ((M.affineMap_embedding h).injective
    (show M.affineMap ⟨x,hm x hx⟩ = M.affineMap ⟨y,hm y hy⟩ from hxy'))

end CheegerColding.GrowthFieldGenerators

namespace Liu.ParallelComplexStructure

open CheegerColding UniformWeight Jacobian MvPolynomial

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin 2 → ℂ) X] [IsManifold 𝓘(ℂ, Fin 2 → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}
local notation "E" => (Fin 2 → ℂ)

theorem surface_full_branches (ha : K.AtlasCompatible 2) (hdim : m+1 = 2*2)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (2-1+2).choose 2 + 1 ≤ Module.finrank ℂ (O 2 p 2))
    (B : GrowthFieldGenerators 2 2 p) (M : B.Equations) :
    ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧
      ∀ e : OpenPartialHomeomorph B.affine E, B.affineProjection = e →
        (∀ z ∈ e.target, eval z M.Q ≠ 0) →
        ∀ A : Set E, IsOpen A → IsPreconnected A → A ⊆ e.target →
        (∀ z ∈ A, eval z P ≠ 0) → (A ∩ B.occupied e).Nonempty →
          volume (A \ B.occupied e) = 0 := by
  let _ := proper_of_complete hc hd
  obtain ⟨P,hP,hvol⟩ := K.high_growth_finite_volume ha hdim hc hd hb hsize B
  refine ⟨P,hP,?_⟩
  intro e he ht A ho hA hs hP' hn
  let L : Fin (m+1) ≃ (Fin 2 ⊕ Fin 2) := Fintype.equivOfCardEq (by simp [hdim])
  let _ : (baseMeasure L).IsAddHaarMeasure := (realCoords L).symm.isAddHaarMeasure_map _
  have hi := B.sheet_inj M (K.high_growth_interpolates ha hdim hc hd hb hsize B) e he ht
  have hf : HolomorphicTuple K B.f := fun j => K.smooth_and_linear ha (B.coordinates j).1
  apply Measure.absolutelyContinuous_isAddHaarMeasure volume (baseMeasure L)
  apply stationary_open_full ho hA (B.occupied_open e) hn
  intro φ hφ hct hsub
  apply integral_gradient_zero hφ hct
  exact surface_distribution K ha hdim hc hd (K.ricci_nonneg hb) hf
    (differentiable_of_coordinates B.coordinates)
    (fun j => (mem_growthSpace.mp (B.coordinates j)).2) L
    (e.open_source.preimage B.graphLift_continuous)
    (fun x hx hx' => B.sheet_closed e he x hx (hs hx')) hi
    (fun t htc hts => hvol _ htc (fun z hz => hP' _ (hts hz))) hφ hct hsub

end Liu.ParallelComplexStructure

end KahlerRigidity
