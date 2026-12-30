import KahlerRigidity.CoverLift
import KahlerRigidity.CheegerColding.Amplification
import KahlerRigidity.CheegerColding.DimensionRigidity

/-!
# Two jet thresholds and the asymptotic growth criterion

The cited Theorem 1.7 follows from the finite-order criterion with an
explicit choice of "sufficiently large". Conversely a single order
above the third threshold produces the dimension bound on a cofinal
sequence of orders. At the upper threshold every jet can be prescribed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Filter MeasureTheory Metric
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity

theorem third_lt_growth {n d : ℕ} {c : ℝ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (h : 2 ^ (n-1) < c * (d : ℝ)) : (N₃ n d : ℝ) < c * (d : ℝ) ^ n := by
  have hb : N₃ n d ≤ (d+1)^(n-1) := by
    rw [N₃, ← Nat.choose_symm_add]
    simpa only [show n-1+d+1-(n-1) = d+1 by omega] using
      Nat.choose_le_sub_pow (n-1+d) (n-1)
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd
  calc
    (N₃ n d : ℝ) ≤ ((d : ℝ)+1)^(n-1) := by exact_mod_cast hb
    _ ≤ (2 * (d : ℝ))^(n-1) := by
      gcongr
      linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]
    _ = 2^(n-1) * (d : ℝ)^(n-1) := mul_pow _ _ _
    _ < c * d * (d : ℝ)^(n-1) := mul_lt_mul_of_pos_right h (by positivity)
    _ = c * (d : ℝ)^n := by
      rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]

namespace Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {p : X}

section Volume

variable [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

/-- Theorem 1.7. One order strictly above the explicit cutoff suffices. -/
theorem theorem_1_7 [MeasurableSpace X] [BorelSpace X]
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) {c : ℝ} (hl : 2^(n-1) < c * (d : ℝ))
    (hsize : c * (d : ℝ)^n ≤ (Module.finrank ℂ (O n p d) : ℝ)) :
    MaximalVolumeGrowth g.volumeMeasure n := by
  have hp : 1 ≤ d := by
    by_contra! h
    simp [show d = 0 by omega] at hl
    exact (not_lt_of_ge (by positivity)) hl
  apply K.theorem_1_8 (p := p) (d := d) ha hdim hc hd hb
  exact Nat.cast_lt (α := ℝ) |>.mp ((third_lt_growth (by omega) hp hl).trans_le hsize)

/-- The finite threshold at one order is equivalent to the asymptotic
lower bound along an unbounded set of integer orders. -/
theorem threshold_iff_growth (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (p : X) :
    (∃ d : ℕ, 1 ≤ d ∧ N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) ↔
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ l : ℕ in atTop,
      c * (l : ℝ)^n ≤ (Module.finrank ℂ (O n p l) : ℝ) := by
  constructor
  · rintro ⟨d,hpos,hsize⟩
    let _ := noncompact_of_threshold hsize
    have ht := (K.estimates ha (by omega) hc hd hb).1
    obtain ⟨c,hc',hl⟩ := growth_amplification ht
      (fun z => smooth_control hd z (ha z).1) hsize
    refine ⟨c / (d : ℝ)^n,by positivity,frequently_atTop.mpr fun b => ?_⟩
    have hd' : (d : ℝ)^n ≠ 0 := by positivity
    refine ⟨d*(b+1), le_trans (Nat.le_succ b) (Nat.le_mul_of_pos_left _ hpos),?_⟩
    rw [Nat.cast_mul, mul_pow, ← mul_assoc, div_mul_cancel₀ _ hd']
    exact hl (b+1) (by omega)
  rintro ⟨c,hc',hl⟩
  obtain ⟨b,hb'⟩ := exists_nat_gt (2^(n-1) / c)
  obtain ⟨d,hd',hs⟩ := frequently_atTop.mp hl (b+1)
  have hcut := (div_lt_iff₀' hc').mp
    (hb'.trans_le (Nat.cast_le.mpr (show b ≤ d by omega)))
  exact ⟨d,by omega,Nat.cast_lt (α := ℝ) |>.mp
    ((third_lt_growth (by omega) (by omega) hcut).trans_le hs)⟩

end Volume

section Jets

variable [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

/-- At equality the Poincaré–Siegel map is bijective at each point,
in every admissible coordinate system there. -/
theorem maximal_jet_bijective (ha : K.AtlasCompatible n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : Module.finrank ℂ (O n p d) = N₁ n d) {q : X}
    (c : AnalyticCoordinates (Fin n) (holomorphicAlgebra n) q) :
    Function.Bijective (c.jet d) := by
  have hlt := (third_le_second hn hpos).trans_lt (second_lt_first hn hpos)
  let _ := noncompact_of_threshold (n := n) (d := d) (p := p) (by omega)
  have ht := K.threeCircle ha hc hd (fun x v _ => K.sectional_nonneg hb x v) q
  have hi := c.jet_injective ht d
  let : Module.Finite ℂ (growthSpace (holomorphicAlgebra n) q d) :=
    (c.orderBound ht).finite d
  let : Finite {b : Fin n →₀ ℕ // weight b ≤ d} :=
    (Finsupp.finite_of_degree_le (σ := Fin n) d).to_subtype
  let := Fintype.ofFinite {b : Fin n →₀ ℕ // weight b ≤ d}
  refine ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
    count_monomials,Fintype.card_fin, growthSpace_center_eq _ q p]
  exact hsize

open MvPolynomial

/-- Every prescribed nonzero homogeneous polynomial of degree d occurs
as the leading term of an extremal growth function at the chosen point. -/
theorem prescribed_extremal (ha : K.AtlasCompatible n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : Module.finrank ℂ (O n p d) = N₁ n d) (q : X)
    (P : MvPolynomial (Fin n) ℂ) (hP : P.IsHomogeneous d) (hne : P ≠ 0) :
    ∃ f : holomorphicAlgebra n (X := X), f ≠ 0 ∧ HasGrowth q d f.val ∧
      HasOrder (K.coordinates ha hd q).taylor f d ∧
      sInf (exponents q f.val) = (d : ℝ) ∧ (K.coordinates ha hd q).term d f = P := by
  let c := K.coordinates ha hd q
  obtain ⟨a,he⟩ := (K.maximal_jet_bijective ha hc hd hb hn hpos hsize c).2
    (fun b => coeff b.val P)
  let f : holomorphicAlgebra n (X := X) := ⟨a.val,a.property.1⟩
  have ht (b : Fin n →₀ ℕ) (hb' : weight b ≤ d) :
      c.taylor b f = coeff b P := congrFun he ⟨b,hb'⟩
  have hp : c.term d f = P := by
    ext b
    by_cases h : weight b = d
    · have h' := ht b h.le
      change coeff b (c.term (weight b) f) = coeff b P at h'
      rwa [h] at h'
    exact ((c.homogeneous f d).coeff_eq_zero h).trans (hP.coeff_eq_zero h).symm
  have hf : f ≠ 0 := fun h => hne (hp.symm.trans (by rw [h,map_zero]))
  have hv (b : Fin n →₀ ℕ) (hb' : weight b < d) : c.taylor b f = 0 :=
    (ht b hb'.le).trans (hP.coeff_eq_zero hb'.ne)
  obtain ⟨ho,he'⟩ := extremal_of_lower_vanishing (d := d)
    (K.orderBound_complete ha hc hd hb q) f hf a.property.2 hv
  exact ⟨f,hf,a.property.2,ho,he',hp⟩

end Jets

end Liu.ParallelComplexStructure
end KahlerRigidity
