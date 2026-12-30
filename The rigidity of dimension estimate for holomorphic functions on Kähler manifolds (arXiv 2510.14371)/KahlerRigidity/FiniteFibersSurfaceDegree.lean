import KahlerRigidity.FiniteFibersStationary

/-!
# Exact finite degree in complex dimension two

For every growth order satisfying the threshold, the original
coordinate map restricts to a proper finite covering over an open set
of full Lebesgue measure. Its degree is precisely the field degree.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open Set Filter MeasureTheory Metric PoincareMT
open scoped ContDiff Topology Manifold Bundle

namespace KahlerRigidity

namespace Liu.ParallelComplexStructure

open CheegerColding UniformWeight Jacobian MvPolynomial

variable {m d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin 2 → ℂ) X] [IsManifold 𝓘(ℂ, Fin 2 → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}
local notation "E" => (Fin 2 → ℂ)

theorem surface_occupies (ha : K.AtlasCompatible 2) (hdim : m+1 = 2*2)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (2-1+d).choose d + 1 ≤ Module.finrank ℂ (O 2 p d))
    (B : GrowthFieldGenerators 2 d p) (M : B.Equations) :
    M.Occupies 1 := by
  let _ := proper_of_complete hc hd
  intro e he ht A ho hA hs _ hn
  let L : Fin (m+1) ≃ (Fin 2 ⊕ Fin 2) := Fintype.equivOfCardEq (by simp [hdim])
  let _ : (baseMeasure L).IsAddHaarMeasure := (realCoords L).symm.isAddHaarMeasure_map _
  have hi := B.sheet_inj M (K.high_growth_interpolates ha hdim hc hd hb hsize B) e he ht
  have hf : HolomorphicTuple K B.f := fun j => K.smooth_and_linear ha (B.coordinates j).1
  apply Measure.absolutelyContinuous_isAddHaarMeasure volume (baseMeasure L)
  apply stationary_open_full ho hA (B.occupied_open e) hn
  intro φ hφ hct hsub
  apply integral_gradient_zero hφ hct
  exact surface_distribution_general K ha hdim hc hd (K.ricci_nonneg hb) hf
    (differentiable_of_coordinates B.coordinates)
    (fun j => (mem_growthSpace.mp (B.coordinates j)).2) L
    (e.open_source.preimage B.graphLift_continuous)
    (fun x hx hx' => B.sheet_closed e he x hx (hs hx')) hi
    hφ hct hsub

open GrowthFieldGenerators

theorem high_growth_surface_degree
    (ha : K.AtlasCompatible 2) (hdim : m+1 = 2*2)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (2-1+d).choose d + 1 ≤ Module.finrank ℂ (O 2 p d))
    (B : GrowthFieldGenerators 2 d p) :
    0 < B.k ∧ B.k ≤ d^2 ∧ IsOpen B.sheetLocus ∧ volume B.sheetLocusᶜ = 0 ∧
    B.sheetLocus ⊆ range B.f ∧
    B.f ⁻¹' B.sheetLocus ⊆ HolomorphicImage.regular B.f ∧
    IsCoveringMapOn B.f B.sheetLocus ∧ IsProperMap (B.sheetLocus.restrictPreimage B.f) ∧
    (∀ z ∈ B.sheetLocus, (B.f ⁻¹' {z}).Finite ∧ (B.f ⁻¹' {z}).ncard = B.k) ∧
    (∀ᵐ z : E ∂volume, B.graphLift '' (B.f ⁻¹' {z}) = B.affineProjection ⁻¹' {z}) := by
  obtain ⟨M⟩ := B.equations_nonempty
  have hs := separated_dense_of_interpolate_sheet (B := B)
    (K.high_growth_interpolates ha hdim hc hd hb hsize B)
  have hh := M.exact_ae one_ne_zero (K.surface_occupies ha hdim hc hd hb hsize B M) hs
  have hcard := exact_on_sheetLocus hs (hh.mono fun _ h => h.2.2.1)
  obtain ⟨x,hx⟩ := B.sheetLocus_preimage_dense.nonempty
  obtain ⟨hfin,hdeg⟩ := hcard (B.f x) hx
  have hk : 0 < B.k := hdeg ▸ (ncard_pos hfin).mpr ⟨x,rfl⟩
  refine ⟨hk,B.bound,B.sheetLocus_open,ae_iff.mp (hh.mono fun _ h => h.1),?_,
    regular_over_sheetLocus hs,actual_covering hs,actual_proper hs,hcard,
    hh.mono fun _ h => h.2.2.2⟩
  intro z hz
  obtain ⟨hfin',hdeg'⟩ := hcard z hz
  obtain ⟨y,hy⟩ := (ncard_pos hfin').mp (hdeg'.symm ▸ hk)
  exact ⟨y,hy⟩

end Liu.ParallelComplexStructure

end KahlerRigidity
