import KahlerRigidity.PaperAuxiliaryOrder

/-!
# The numerical vanishing order and the polynomial Poincaré–Siegel map

The vanishing order is the maximum in Definition 2.1 in centered
coordinates. We prove that the maximum exists for each nonzero function
of polynomial growth. The comparison uses the actual infimum of real
growth exponents. We retain both the polynomial and its evaluation as
linear maps in Theorem 2.4.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open PoincareMT MvPolynomial Filter
open scoped Topology Manifold ContDiff

namespace KahlerRigidity

namespace AnalyticCoordinates

variable {n d k : ℕ} {X : Type*} [MetricSpace X] {A : Subalgebra ℂ (X → ℂ)}
  {p : X} (c : AnalyticCoordinates (Fin n) A p)

/-- Definition 2.1 in the Taylor coordinates. The nonzero hypothesis
in the maximum theorem excludes the unbounded set for the zero germ. -/
def vanishingOrder (f : A) : ℕ :=
  sSup {j : ℕ | ∀ b, weight b < j → c.taylor b f = 0}

theorem order_maximal {f : A} (hk : HasOrder c.taylor f k) :
    IsGreatest {j : ℕ | ∀ b, weight b < j → c.taylor b f = 0} k := by
  obtain ⟨b,hb,hne⟩ := hk.2
  exact ⟨hk.1,fun j hj => le_of_not_gt fun h => hne (hj b (hb.trans_lt h))⟩

theorem vanishingOrder_eq {f : A} (hk : HasOrder c.taylor f k) :
    c.vanishingOrder f = k := (c.order_maximal hk).csSup_eq

/-- A nonzero polynomial-growth function has a first nonzero homogeneous
Taylor term. In particular the supremum defining the order is attained. -/
theorem hasOrder_vanishingOrder (ho : OrderBound p c.taylor)
    {f : A} (hf : f ≠ 0) (hg : (exponents p f.val).Nonempty) :
    HasOrder c.taylor f (c.vanishingOrder f) := by
  classical
  obtain ⟨t,ht⟩ := hg
  obtain ⟨b,_,hne⟩ := ho f hf t ht
  have h : ∃ j : ℕ, ∃ a, weight a = j ∧ c.taylor a f ≠ 0 :=
    ⟨weight b,b,rfl,hne⟩
  have hk : HasOrder c.taylor f (Nat.find h) := by
    refine ⟨fun a ha => ?_, Nat.find_spec h⟩
    by_contra he
    exact ha.not_ge (Nat.find_min' h ⟨a,rfl,he⟩)
  rwa [c.vanishingOrder_eq hk]

theorem vanishingOrder_le_degree (ho : OrderBound p c.taylor)
    {f : A} (hf : f ≠ 0) (hg : (exponents p f.val).Nonempty) :
    (c.vanishingOrder f : ℝ) ≤ sInf (exponents p f.val) :=
  c.le_degree ho hg (c.hasOrder_vanishingOrder ho hf hg)

/-- Definition 2.3 with codomain the polynomials of total degree at most d. -/
def poincareSiegelPolynomial (d : ℕ) :
    growthSpace A p d →ₗ[ℂ] restrictTotalDegree (Fin n) ℂ d where
  toFun f := ⟨c.truncated d ⟨f.val,f.property.1⟩,
    (mem_restrictTotalDegree ..).mpr (c.truncated_degree _ d)⟩
  map_add' f g := Subtype.ext (map_add (c.truncated d)
    ⟨f.val,f.property.1⟩ ⟨g.val,g.property.1⟩)
  map_smul' a f := Subtype.ext (map_smul (c.truncated d) a ⟨f.val,f.property.1⟩)

/-- The function-space map is exactly evaluation of the polynomial map. -/
theorem poincareSiegel_eval (f : growthSpace A p d) (z : EuclideanSpace ℂ (Fin n)) :
    (c.poincareSiegel d f).val z = eval z (c.poincareSiegelPolynomial d f).val := rfl

theorem poincareSiegelPolynomial_remainder (f : growthSpace A p d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 (0 : Fin n → ℂ),
      ‖f.val (c.param z) - eval z (c.poincareSiegelPolynomial d f).val‖ ≤
        M * ‖z‖^(d+1) :=
  c.truncated_remainder ⟨f.val,f.property.1⟩ d

theorem poincareSiegelPolynomial_injective (ho : OrderBound p c.taylor) (d : ℕ) :
    Function.Injective (c.poincareSiegelPolynomial d) := by
  intro f g he
  apply c.poincareSiegel_injective ho d
  apply Subtype.ext
  funext z
  rw [c.poincareSiegel_eval,c.poincareSiegel_eval,he]

end AnalyticCoordinates

namespace Liu.ParallelComplexStructure

variable {m n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

/-- A centered coordinate choice need not be the preferred chart.
The compact case follows from constancy and the local vanishing bound. -/
theorem orderBound_in_coordinates (ha : K.AtlasCompatible n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) {p : X}
    (c : AnalyticCoordinates (Fin n) (holomorphicAlgebra n) p) :
    OrderBound p c.taylor := by
  by_cases h : CompactSpace X
  · intro f hf t ht
    by_contra! hv
    obtain ⟨M,_,hM⟩ := c.vanishing_bound (k := 1) f
      (fun b hb => hv b (by rw [show weight b = 0 by omega,Nat.cast_zero]; exact ht.1))
    have hz : f.val p = 0 := norm_le_zero_iff.mp (by simpa using hM.self_of_nhds)
    have hh : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ,ℂ) f.val := f.property
    exact hf (Subtype.ext (funext fun y => (hh.apply_eq_of_compactSpace y p).trans hz))
  let : NoncompactSpace X := not_compactSpace_iff.mp h
  exact c.orderBound (K.threeCircle ha hc hd (fun x u _ => K.sectional_nonneg hb x u) p)

/-- Theorem 2.4 with the numerical order, any centered analytic coordinates,
and the injective maps to bounded-degree polynomials and to growth functions.
The dimension comparison follows by taking ranks of the polynomial map. -/
theorem theorem_2_4_in_coordinates (ha : K.AtlasCompatible n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) {p : X}
    (c : AnalyticCoordinates (Fin n) (holomorphicAlgebra n) p) (d : ℕ) :
    (∀ f : holomorphicAlgebra n (X := X), f ≠ 0 → (exponents p f.val).Nonempty →
      IsGreatest {j : ℕ | ∀ b, weight b < j → c.taylor b f = 0} (c.vanishingOrder f) ∧
        (c.vanishingOrder f : ℝ) ≤ sInf (exponents p f.val)) ∧
    Function.Injective (c.poincareSiegelPolynomial d) ∧
    Function.Injective (c.poincareSiegel d) ∧
    Module.finrank ℂ (O n p d) ≤ Module.finrank ℂ (euclideanSpaceO (n := n) 0 d) := by
  have ho := K.orderBound_in_coordinates ha hc hd hb c
  have hi := c.poincareSiegelPolynomial_injective ho d
  refine ⟨fun f hf hg => ⟨c.order_maximal (c.hasOrder_vanishingOrder ho hf hg),
    c.vanishingOrder_le_degree ho hf hg⟩,hi,c.poincareSiegel_injective ho d,?_⟩
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_degree_le,Fintype.card_fin] at h
  rw [euclideanSpaceO_dimension]
  exact h

/-- The order inequality for any nonzero function in the given growth space. -/
theorem theorem_2_4_nonzero (ha : K.AtlasCompatible n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) {p : X} {d : ℕ} (f : O n p d) (hf : f ≠ 0) :
    ((K.coordinates ha hd p).vanishingOrder ⟨f.val,f.property.1⟩ : ℝ) ≤
      sInf (exponents p f.val) :=
  (K.coordinates ha hd p).vanishingOrder_le_degree (K.orderBound_complete ha hc hd hb p)
    (fun h => hf (Subtype.ext (congrArg (fun u : holomorphicAlgebra n (X := X) => u.val) h)))
    ⟨_,HasGrowth.mem_exponents f.property.2⟩

end Liu.ParallelComplexStructure
end KahlerRigidity
