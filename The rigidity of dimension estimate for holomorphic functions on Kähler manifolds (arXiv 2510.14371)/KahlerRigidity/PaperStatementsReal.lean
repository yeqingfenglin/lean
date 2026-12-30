import KahlerRigidity.PaperStatementsGrowth
import KahlerRigidity.PaperStatementsOrder

/-!
# Dimension comparisons at arbitrary real growth exponents

For a real order the multiplicity bound gives an injective Taylor
polynomial of degree at most the floor of that order. For Theorem 1.7
we pass to the ceiling, using that it is at most twice the given order
once the latter is at least one.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open PoincareMT MeasureTheory MvPolynomial
open scoped Manifold ContDiff

namespace KahlerRigidity

open Liu.GrowthApproximation

namespace AnalyticCoordinates

variable {n : ℕ} {X : Type*} [MetricSpace X] {A : Subalgebra ℂ (X → ℂ)}
  {p : X} (c : AnalyticCoordinates (Fin n) A p)

/-- Real growth order, integer Taylor cutoff. -/
def realPoincareSiegelPolynomial (d : ℝ) :
    realGrowth A p d →ₗ[ℂ] restrictTotalDegree (Fin n) ℂ ⌊d⌋₊ where
  toFun f := ⟨c.truncated ⌊d⌋₊ ⟨f.val,f.property.1⟩,
    (mem_restrictTotalDegree ..).mpr (c.truncated_degree _ _)⟩
  map_add' f g := Subtype.ext (map_add (c.truncated _)
    ⟨f.val,f.property.1⟩ ⟨g.val,g.property.1⟩)
  map_smul' a f := Subtype.ext (map_smul (c.truncated _) a ⟨f.val,f.property.1⟩)

theorem realPoincareSiegelPolynomial_injective (ho : OrderBound p c.taylor)
    {d : ℝ} (hd : 0 ≤ d) : Function.Injective (c.realPoincareSiegelPolynomial d) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hne
  let u : A := ⟨f.val,f.property.1⟩
  have hu : u ≠ 0 := fun h =>
    hne (Subtype.ext (congrArg (fun a : A => a.val) h))
  have hz : c.truncated ⌊d⌋₊ u = 0 := by
    exact congrArg (fun P : restrictTotalDegree (Fin n) ℂ ⌊d⌋₊ => P.val) hf
  obtain ⟨b,hb,hb'⟩ := ho u hu d ((mem_realGrowth hd).mp f.property).2
  exact hb' (by rw [← c.truncated_coeff u ((Nat.le_floor_iff hd).mpr hb),hz,coeff_zero])

end AnalyticCoordinates

namespace Liu.ParallelComplexStructure

open CheegerColding

variable {m n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

local notation "E" => EuclideanSpace ℂ (Fin n)

section Order

variable [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

/-- Theorem 2.4 also gives the sharp dimension comparison for real d.
The intermediate bound counts exactly the monomials of weight at most d. -/
theorem theorem_2_4_real (ha : K.AtlasCompatible n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (p : X) {d : ℝ} (hd' : 0 ≤ d) :
    Function.Injective ((K.coordinates ha hd p).realPoincareSiegelPolynomial d) ∧
    Module.finrank ℂ (realGrowth (holomorphicAlgebra n) p d) ≤ (n + ⌊d⌋₊).choose ⌊d⌋₊ ∧
    Module.finrank ℂ (realGrowth (holomorphicAlgebra n) p d) ≤
      Module.finrank ℂ (realGrowth (holAlgebra 𝓘(ℂ,E) E) 0 d) := by
  have hi := (K.coordinates ha hd p).realPoincareSiegelPolynomial_injective
    (K.orderBound_complete ha hc hd hb p) hd'
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_degree_le,Fintype.card_fin] at h
  refine ⟨hi,h,h.trans ?_⟩
  let A := holAlgebra 𝓘(ℂ,E) E
  have hu : realGrowth A 0 d ≤ euclideanSpaceO (n := n) 0 ⌈d⌉₊ := by
    rw [euclideanSpaceO,← realGrowth_nat]
    exact realGrowth_mono A 0 (Nat.le_ceil d)
  have hp : 0 < Module.finrank ℂ (euclideanSpaceO (n := n) 0 ⌈d⌉₊) := by
    rw [euclideanSpaceO_dimension]
    exact Nat.choose_pos (by omega)
  let _ := Module.finite_of_finrank_pos hp
  let _ := Submodule.finiteDimensional_of_le hu
  rw [← euclideanSpaceO_dimension (0 : E)]
  apply Submodule.finrank_mono
  rw [euclideanSpaceO,← realGrowth_nat]
  exact realGrowth_mono A 0 (Nat.floor_le hd')

end Order

section Volume

variable [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

/-- Theorem 1.7 at any sufficiently large real order. -/
theorem theorem_1_7_real [MeasurableSpace X] [BorelSpace X]
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) :
    ∀ c : ℝ, 0 < c → ∃ d₀ : ℝ, 1 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ p : X,
      c * d^n ≤ (Module.finrank ℂ (realGrowth (holomorphicAlgebra n) p d) : ℝ) →
        MaximalVolumeGrowth g.volumeMeasure n := by
  intro c hpos
  obtain ⟨d₀,h₀,h⟩ := K.theorem_1_7_large_order ha hdim hc hd hb (c / 2^n) (by positivity)
  have h₁ : (1 : ℝ) ≤ d₀ := by exact_mod_cast h₀
  refine ⟨d₀,h₁,?_⟩
  intro d hd₀ p hsize
  have hlow := h₁.trans hd₀
  have hup : (⌈d⌉₊ : ℝ) ≤ d * 2 := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hlow)]
  have hle : realGrowth (holomorphicAlgebra n) p d ≤ O n p ⌈d⌉₊ := by
    rw [O,← realGrowth_nat]
    exact realGrowth_mono _ _ (Nat.le_ceil d)
  let _ : Module.Finite ℂ (O n p ⌈d⌉₊) := (K.orderBound_complete ha hc hd hb p).finite _
  apply h ⌈d⌉₊ (Nat.cast_le.mp (hd₀.trans (Nat.le_ceil d))) p
  calc
    c / 2^n * (⌈d⌉₊ : ℝ)^n ≤ c / 2^n * (d * 2)^n := by gcongr
    _ = c * d^n := by rw [mul_pow]; field_simp
    _ ≤ _ := hsize.trans (Nat.cast_le.mpr (Submodule.finrank_mono hle))

end Volume

end Liu.ParallelComplexStructure
end KahlerRigidity
