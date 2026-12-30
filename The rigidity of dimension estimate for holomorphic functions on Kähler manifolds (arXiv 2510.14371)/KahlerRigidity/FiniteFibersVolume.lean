import KahlerRigidity.FiniteFibersUnit
import KahlerRigidity.FiniteFibersIntegrable

/-!
# Finite Riemannian volume over compact sets off a divisor

The weighted section supplied by the analytic argument extends to a
rational function on the affine model. A compactness argument on that
model gives a strictly positive lower bound on the weighted integrand
above any compact set avoiding the divisor, outside the compact support
of the original cutoff.
-/

noncomputable section
set_option autoImplicit false

open PoincareMT Set Filter Real
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure

open CheegerColding UniformWeight MeasureTheory

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X} {f : X → ℂ}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "Iₙ" => 𝓘(ℂ, Fin n → ℂ)
local notation "E" => (Fin n → ℂ)

open MvPolynomial

/-- The original coordinate map has locally finite pushforward volume
away from a single polynomial hypersurface on the base. -/
theorem high_growth_finite_volume
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d))
    (B : GrowthFieldGenerators n d p) :
    ∃ P : MvPolynomial (Fin n) ℂ, P ≠ 0 ∧ ∀ S : Set E, IsCompact S →
      (∀ z ∈ S, eval z P ≠ 0) → g.volumeMeasure (B.f ⁻¹' S) < ⊤ := by
  let _ := g.volumeMeasure_isLocallyFinite
  obtain ⟨x,hx⟩ := B.regular.nonempty
  obtain ⟨H,hH,hn,ψ,w,hψ,hw,hp,hi⟩ :=
    K.regular_sheet_integrable ha hdim hc hd hb hsize B hx
  obtain ⟨P,hP,h⟩ := B.weighted_lower hH ⟨x,hn⟩
  refine ⟨P,hP,fun S hs he => ?_⟩
  obtain ⟨c,hc',hl⟩ := h _ hs he w hw hp
  let T := {y | c ≤ ‖(H-ψ) y‖^2 * w (B.f y)}
  have ht : g.volumeMeasure T < ⊤ := hi.measure_ge_lt_top hc'
  have hs' : B.f ⁻¹' S ⊆ tsupport ψ ∪ T := by
    intro y hy
    by_cases h' : y ∈ tsupport ψ
    · exact Or.inl h'
    right
    change c ≤ ‖(H-ψ) y‖^2 * w (B.f y)
    rw [Pi.sub_apply,image_eq_zero_of_notMem_tsupport h',sub_zero]
    exact hl y hy
  exact ((measure_mono hs').trans (measure_union_le _ _)).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hψ.measure_lt_top,ht⟩)

end KahlerRigidity.Liu.ParallelComplexStructure
