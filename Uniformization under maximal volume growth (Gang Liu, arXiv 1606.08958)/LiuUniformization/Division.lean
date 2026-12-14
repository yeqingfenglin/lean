import LiuUniformization.Order
import LiuUniformization.Product

/-!
# Holomorphic division and exact orders under nonnegative bisectional curvature

The holomorphic quotient is specified by multiplication so the assertions
also apply across the zero locus of the denominator. The proof uses the
three-circle and interior gradient estimates, without a Green kernel.
-/

noncomputable section
set_option autoImplicit false
open PoincareMT
open scoped Manifold ContDiff Bundle

namespace KahlerRigidity.Liu

variable {X : Type*} [MetricSpace X] {p : X} {f g : X → ℂ}
  {A : Subalgebra ℂ (X → ℂ)}

/-- Real and integral formulations of polynomial growth agree after
raising the upper bound to an integer. -/
theorem growthSpace_of_exponents (hg : g ∈ A) (hg' : (exponents p g).Nonempty) :
    ∃ k : ℕ, g ∈ growthSpace A p k := by
  obtain ⟨e,he⟩ := hg'
  obtain ⟨k,hk⟩ := exists_nat_ge e
  obtain ⟨_,M,hM,h⟩ := exponent_mono he hk
  exact ⟨k,hg,M,hM,fun y => by simpa only [Real.rpow_natCast] using h y⟩

namespace ParallelComplexStructure

variable {m n : ℕ} [ConnectedSpace X] [NoncompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {G : RiemannianMetric (m+1) X} {D : LeviCivitaData G} (K : ParallelComplexStructure D)
  (ha : K.AtlasCompatible n) (hc : MetricComplete G)
  (hd : ∀ x y, dist x y = (G.edist x y).toReal) (hb : K.NonnegativeBisectional)

include ha hc hd hb

/-- Exact additivity of the real growth degree, with no cone assumption. -/
theorem growth_degree_mul (hm : 0 < m)
    (hf : f ∈ holomorphicAlgebra n) (hn : f ≠ 0) (hpf : (exponents p f).Nonempty)
    (hg : g ∈ holomorphicAlgebra n) (hn' : g ≠ 0) (hpg : (exponents p g).Nonempty) :
    sInf (exponents p (f*g)) = sInf (exponents p f) + sInf (exponents p g) := by
  let _ : ProperSpace X := proper_of_complete hc hd
  obtain ⟨ht,hl⟩ := K.estimates ha hm hc hd hb
  obtain ⟨k,hk⟩ := growthSpace_of_exponents hg hpg
  obtain ⟨C,hC,h⟩ := maxModulus_product_lower ht hl p k
  have hcf := MDifferentiable.continuous hf
  have hcg := MDifferentiable.continuous hg
  exact degree_mul_of_maxModulus (ht p) hf hcf hn hpf hg hcg hn' hpg hC
    (h f g hf hcf hn hk hcg hn')

/-- Mok's polynomial growth conclusion in the bisectional curvature
setting, retaining any given upper bound on the numerator. -/
theorem growth_of_holomorphic_quotient (hm : 0 < m)
    (hf : f ∈ holomorphicAlgebra n)
    (hg : g ∈ holomorphicAlgebra n) (hn' : g ≠ 0) (hpg : (exponents p g).Nonempty)
    {e : ℝ} (hprod : e ∈ exponents p (f*g)) : e ∈ exponents p f := by
  let _ : ProperSpace X := proper_of_complete hc hd
  obtain ⟨ht,hl⟩ := K.estimates ha hm hc hd hb
  obtain ⟨k,hk⟩ := growthSpace_of_exponents hg hpg
  by_cases hn : f = 0
  · exact ⟨hprod.1,0,le_rfl,fun x => by simp [hn]⟩
  obtain ⟨C,hC,h⟩ := maxModulus_product_lower ht hl p k
  have hcf := MDifferentiable.continuous hf
  have hcg := MDifferentiable.continuous hg
  exact exponent_of_product_bound (ht p) hcf hg hcg hn' hC (h f g hf hcf hn hk hcg hn') hprod

/-- The degree cancellation in Lemma 6.1 of arXiv:1606.08958v2. -/
theorem quotient_degree (hm : 0 < m)
    (hf : f ∈ holomorphicAlgebra n)
    (hg : g ∈ holomorphicAlgebra n) (hn' : g ≠ 0) (hpg : (exponents p g).Nonempty)
    {d : ℝ} (hd' : 0 ≤ d) (hprod : d + sInf (exponents p g) ∈ exponents p (f*g)) :
    d ∈ exponents p f := by
  let _ : ProperSpace X := proper_of_complete hc hd
  obtain ⟨ht,hl⟩ := K.estimates ha hm hc hd hb
  by_cases hn : f = 0
  · exact ⟨hd',0,le_rfl,fun x => by simp [hn]⟩
  obtain ⟨k,hk⟩ := growthSpace_of_exponents hg hpg
  obtain ⟨C,hC,h⟩ := maxModulus_product_lower ht hl p k
  have hcf := MDifferentiable.continuous hf
  have hcg := MDifferentiable.continuous hg
  exact cancel_growth_exponent (ht p) hf hcf hg hcg hn' hpg hC
    (h f g hf hcf hn hk hcg hn') hd' hprod

end ParallelComplexStructure
end KahlerRigidity.Liu

