import Applications.GrowthRank
import Applications.SharpThresholds

/-!
# The growth criterion of Theorem 1.7

At one integral order the universal implication has an exact numerical
criterion. At a real exponent the original argument of Section 4.1
applies at the next integer. In dimension zero every positive-radius
ball is the whole space.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open PoincareMT MeasureTheory Metric
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity

open Liu.GrowthApproximation

section Centers

variable {Y : Type*} [MetricSpace Y]

/-- The full set of admissible exponents in Definition 2.2 is
independent of the base point used in Definition 1.4. -/
theorem exponents_center_eq (p q : Y) (f : Y → ℂ) :
    exponents p f = exponents q f := by
  have h (x z : Y) : exponents x f ⊆ exponents z f := by
    rintro t ⟨ht,M,hM,hb⟩
    refine ⟨ht,M * (1 + dist x z)^t,by positivity,fun y => ?_⟩
    rw [mul_assoc,← Real.mul_rpow (by positivity) (by positivity)]
    refine (hb y).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) ?_ ht) hM)
    linarith only [dist_triangle x z y,mul_nonneg
      (dist_nonneg (x := x) (y := z)) (dist_nonneg (x := z) (y := y))]
  exact Set.Subset.antisymm (h p q) (h q p)

theorem degree_center_eq (p q : Y) (f : Y → ℂ) :
    sInf (exponents p f) = sInf (exponents q f) :=
  congrArg sInf (exponents_center_eq p q f)

theorem realGrowth_center_eq (A : Subalgebra ℂ (Y → ℂ)) (p q : Y)
    {a : ℝ} (ha : 0 ≤ a) : realGrowth A p a = realGrowth A q a := by
  ext f
  rw [mem_realGrowth ha,mem_realGrowth ha,exponents_center_eq p q f]

theorem growthSpectrum_center_eq (A : Subalgebra ℂ (Y → ℂ)) (p q : Y)
    (d : ℕ) : growthSpectrum A p d = growthSpectrum A q d := by
  unfold growthSpectrum
  simp_rw [CheegerColding.growthSpace_center_eq A p q,exponents_center_eq p q]

end Centers

/-- At a fixed integral order, a lower bound by c times d to the n-th
power forces maximal volume growth exactly above the product example.
Rounding is necessary because the dimension is an integer. -/
theorem liu_criterion_iff {n d : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    ForcesMaximalVolume n d ⌈c * (d:ℝ)^n⌉₊ ↔ (N₃ n d:ℝ) < c * (d:ℝ)^n := by
  rw [forcesMaximalVolume_iff hn,← Nat.lt_iff_add_one_le,Nat.lt_ceil]

/-- The order can be chosen before the manifold. -/
theorem uniform_large_order {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) :
    ∀ d : ℕ, ⌊2^(n-1)/c⌋₊ < d → ForcesMaximalVolume n d ⌈c * (d:ℝ)^n⌉₊ := by
  intro d hd
  apply (liu_criterion_iff hn c).mpr
  have hd' : ⌊2^(n-1)/c⌋₊ + 1 ≤ d := hd
  apply third_lt_growth hn (by omega)
  exact (div_lt_iff₀' hc).mp ((Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hd'))

namespace Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding

variable {m n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

theorem volume_growth_of_dimension_zero [ChartedSpace (Fin 0 → ℂ) X]
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal) :
    MaximalVolumeGrowth g.volumeMeasure 0 := by
  let _ : Subsingleton X := point_of_dimension_zero (n:=0) rfl
  let p := Classical.choice (inferInstance : Nonempty X)
  have hpos := ENNReal.toReal_pos (volume_ball_pos (g:=g) p 1 zero_lt_one).ne'
    (volume_ball_ne_top hc hd p 1 zero_lt_one)
  refine ⟨p,_,hpos,fun r hr => ?_⟩
  have hball : ball p r = ball p 1 := by
    ext x
    simp [mem_ball,Subsingleton.elim x p,hr]
  rw [hball,mul_zero,pow_zero,mul_one]

/-- The real-order form of Theorem 1.7 through the original harmonic
dimension comparison. A single sufficiently large exponent suffices. -/
theorem theorem_1_7_all_dimensions
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) :
    ∀ c : ℝ, 0 < c → ∃ d₀ : ℝ, 1 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ p : X,
      c * d^n ≤ (Module.finrank ℂ (realGrowth (holomorphicAlgebra n) p d) : ℝ) →
        MaximalVolumeGrowth g.volumeMeasure n := by
  intro c hpos
  have hdim := K.real_dimension_of_atlas ha (Classical.choice (inferInstance : Nonempty X))
  cases m with
  | zero =>
    have hn : n = 0 := by omega
    subst n
    exact ⟨1,le_rfl,fun _ _ _ _ => volume_growth_of_dimension_zero hc hd⟩
  | succ m =>
    obtain ⟨d₀,h₀,h⟩ :=
      K.theorem_1_7_paper ha hdim hc hd hb (c / 2^n) (by positivity)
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

/-- The main results of Section 1 for a single complete Kähler metric.
The real-order growth criterion uses Theorem 1.7. Both rigidity hypotheses are
existential and stated in cardinal dimension. -/
theorem paper_main_results
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) :
    (∀ (p : X) (a : ℝ), 0 ≤ a →
      FiniteDimensional ℂ (realGrowth (holomorphicAlgebra n) p a) ∧
      Module.rank ℂ (realGrowth (holomorphicAlgebra n) p a) ≤ ↑(N₁ n ⌊a⌋₊)) ∧
    (∀ c : ℝ, 0 < c → ∃ d₀ : ℝ, 1 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ p : X,
      c * d^n ≤ (Module.finrank ℂ (realGrowth (holomorphicAlgebra n) p d) : ℝ) →
        MaximalVolumeGrowth g.volumeMeasure n) ∧
    (∀ (p : X) (d : ℕ), FiniteDimensional ℂ (O n p d) ∧
      Module.rank ℂ (O n p d) ≤ ↑(N₁ n d) ∧
      (1 ≤ d → (Module.rank ℂ (O n p d) = ↑(N₁ n d) ↔ FlatAt n p))) ∧
    ((∃ (p : X) (d : ℕ), 1 ≤ d ∧ ↑(N₂ n d + 1) ≤ Module.rank ℂ (O n p d)) →
      SimplyConnectedSpace X ∧ ∀ q : X, FlatAt n q) ∧
    ((∃ (p : X) (d : ℕ), 1 ≤ d ∧ ↑(N₃ n d + 1) ≤ Module.rank ℂ (O n p d)) →
      MaximalVolumeGrowth g.volumeMeasure n ∧ BiholomorphicToSpace n X) :=
  ⟨fun p _ ha' => K.growth_rank_real ha hc hd (K.sectionalLowerBound_of_bisectional hb) p ha',
    K.theorem_1_7_all_dimensions ha hc hd hb, K.rigidity_by_rank ha hc hd hb⟩

end Liu.ParallelComplexStructure
end KahlerRigidity
