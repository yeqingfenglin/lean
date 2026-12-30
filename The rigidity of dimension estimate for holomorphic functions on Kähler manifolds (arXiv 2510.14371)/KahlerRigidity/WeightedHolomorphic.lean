import KahlerRigidity.AtlasInverse
import KahlerRigidity.UniformWeightBridge
import KahlerRigidity.WeightedSmooth

/-!
# Holomorphic interpolation in the presence of a regular sheet

For every positive smoothing parameter the weighted approximation theorem
gives a holomorphic approximant. The error estimate stays uniform when the
parameter tends to zero. The limiting function belongs to a fixed finite
dimensional growth space and separates one regular point from the entire
remaining fiber, including its critical points.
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
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ, E)


theorem holomorphic_weighted_approximation
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    {φ ψ : X → ℝ} {M : ℝ} (hφ : ContMDiff Iᵣ 𝓘(ℝ, ℝ) ∞ φ)
    (hψ : ContMDiff Iᵣ 𝓘(ℝ, ℝ) ∞ ψ) (cψ : HasCompactSupport ψ) (hM : 0 ≤ M)
    (he : ∀ x v, planeEnergy K ψ x v * Real.exp (-φ x) ≤ M * K.planeTrace φ x v) :
    ∃ H ∈ holomorphicAlgebra n, WeightedBound g.volumeMeasure (H - (fun x => (ψ x : ℂ))) φ
      (g.volumeMeasure.real (tsupport ψ) * M) := by
  let _ := proper_of_complete hc hd
  obtain ⟨H,hs,hl,hbound⟩ :=
    smooth_weighted_approximation K (Nat.succ_pos _) hc hφ hψ cψ (K.ricci_nonneg hb) hM he
  exact ⟨H,K.holomorphic_of_smooth_and_linear ha hdim hs hl,hbound⟩

/-- Interpolation with an explicit growth order independent of the regular
point and of the number of sheets. -/
theorem regular_sheet_interpolation
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d))
    (B : GrowthFieldGenerators n d p) {x : X} (hx : x ∈ HolomorphicImage.regular B.f) :
    ∃ f ∈ O n p (d*(n+2)-n), f x = 1 ∧ ∀ y, B.f y = B.f x → y ≠ x → f y = 0 := by
  obtain ⟨ψ,hs⟩ := sheet_data K ha hdim B hx
  obtain ⟨M,hM,hbound⟩ := hs.estimate
  have hH (r : ℝ) (hr : 0 < r) := K.holomorphic_weighted_approximation ha hdim hc hd hb
    (hs.regularity (r^2) (by positivity)) hs.smooth hs.compact hM
    (hbound (r^2) (by positivity))
  choose! H hhol herr using hH
  refine interpolate_sheet K ha hdim hc hd hb hsize B hs
    (M := g.volumeMeasure.real (tsupport ψ) * M)
    (mul_nonneg measureReal_nonneg hM) (H := H) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact ⟨hhol r hr,herr r hr⟩

end KahlerRigidity.Liu.ParallelComplexStructure
