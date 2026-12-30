import Applications.RigidityTheorems
import Applications.SectionalQuestions
import KahlerRigidity.PaperStatementsReal
import KahlerRigidity.Coefficients

/-!
# Growth dimensions as cardinal ranks

The bounds in the paper concern the actual dimension of the space of
holomorphic functions. Prove finite dimensionality explicitly, also on
compact manifolds. For real exponents, interpolation on dilations
identifies the Euclidean growth space exactly at the integer cutoff.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open PoincareMT MeasureTheory MvPolynomial Filter
open scoped Manifold ContDiff Topology

namespace KahlerRigidity

open Liu.GrowthApproximation

variable {n : ℕ}

local notation "E" => EuclideanSpace ℂ (Fin n)

/-- The Euclidean comparison in Definition 1.4 is constant on each
interval from an integer up to, but excluding, the next integer. -/
theorem euclidean_real_growth_eq (p : E) {d : ℝ} (hd : 0 ≤ d) :
    realGrowth (holAlgebra 𝓘(ℂ,E) E) p d = euclideanSpaceO p ⌊d⌋₊ := by
  apply le_antisymm
  · intro f hf
    have hceil : f ∈ euclideanSpaceO p ⌈d⌉₊ := by
      rw [euclideanSpaceO,← realGrowth_nat]
      exact realGrowth_mono _ p (Nat.le_ceil d) hf
    obtain ⟨P,_,he⟩ := theorem_2_7 hceil
    obtain ⟨M,hM,hb⟩ := hf.2
    let R (t : ℝ) := 1 + dist (0:ℝ) t
    have hR (t : ℝ) : 1 ≤ R t := by simp [R]
    have hpos (t : ℝ) := zero_lt_one.trans_le (hR t)
    let Q (t : ℝ) := dilate (R t) P
    have hQ (t : ℝ) : (Q t).totalDegree ≤ P.totalDegree := degree_dilate _ _
    let U := realGrowth (⊤ : Subalgebra ℂ (ℝ → ℂ)) 0 d
    have hv (z : Fin n → ℂ) : (fun t => eval z (Q t)) ∈ U := by
      let y : E := WithLp.toLp 2 z
      refine ⟨by trivial, M * (1 + ‖p‖ + ‖y‖) ^ d,by positivity,fun t => ?_⟩
      dsimp only [Q]
      rw [eval_dilate]
      change ‖eval ((R t : ℂ) • y : E) P‖ ≤ M * (1 + ‖p‖ + ‖y‖) ^ d * R t ^ d
      rw [he, mul_assoc,← Real.mul_rpow (by positivity) (hpos _).le]
      apply (hb _).trans
      apply mul_le_mul_of_nonneg_left _ hM
      apply Real.rpow_le_rpow (by positivity) _ hd
      have hh := dist_le_norm_add_norm p ((R t : ℂ) • y)
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hpos _)] at hh
      nlinarith [hR t,norm_nonneg p]
    have hdeg : P.totalDegree ≤ ⌊d⌋₊ := by
      rw [totalDegree,Finset.sup_le_iff]
      intro a ha
      change weight a ≤ ⌊d⌋₊
      rw [Nat.le_floor_iff hd]
      by_contra! hlt
      obtain ⟨_,N,_,hN⟩ := coeff_mem_of_eval_mem U Q hQ hv a
      have hc := norm_pos_iff.mpr (mem_support_iff.mp ha)
      obtain ⟨t,ht,ht'⟩ := ((eventually_ge_atTop (1:ℝ)).and
        ((tendsto_rpow_atTop (sub_pos.mpr hlt)).eventually
          (eventually_gt_atTop (N / ‖coeff a P‖)))).exists
      have hz := hN (t-1)
      have heq : R (t-1) = t := by
        unfold R
        rw [dist_zero_left,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht)]
        ring
      change ‖coeff a (dilate (R (t-1)) P)‖ ≤ N * R (t-1)^d at hz
      have ht₀ := zero_lt_one.trans_le ht
      rw [heq,coeff_dilate,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos ht₀,← Real.rpow_natCast] at hz
      rw [Real.rpow_sub ht₀] at ht'
      have hlt' := (div_lt_iff₀' hc).mp ht'
      rw [← mul_div_assoc] at hlt'
      exact hz.not_gt ((lt_div_iff₀ (Real.rpow_pos_of_pos ht₀ d)).mp hlt')
    rw [euclideanSpaceO,CheegerColding.growthSpace_center_eq _ p 0]
    refine mem_growthSpace.mpr ⟨hf.1,?_⟩
    let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)
    rw [← funext he]
    exact (growth_of_polynomial hdeg).comp_lipschitz e.lipschitz (map_zero e)
  rw [euclideanSpaceO,← realGrowth_nat]
  exact realGrowth_mono _ p (Nat.floor_le hd)

theorem euclidean_real_rank (p : E) {d : ℝ} (hd : 0 ≤ d) :
    FiniteDimensional ℂ (realGrowth (holAlgebra 𝓘(ℂ,E) E) p d) ∧
    Module.rank ℂ (realGrowth (holAlgebra 𝓘(ℂ,E) E) p d) = ↑(N₁ n ⌊d⌋₊) := by
  rw [euclidean_real_growth_eq p hd]
  have hp : 0 < Module.finrank ℂ (euclideanSpaceO p ⌊d⌋₊) := by
    rw [euclideanSpaceO_dimension]
    exact Nat.choose_pos (Nat.le_add_left _ _)
  let h := Module.finite_of_finrank_pos hp
  refine ⟨h,?_⟩
  rw [← Module.finrank_eq_rank,euclideanSpaceO_dimension,N₁]

namespace Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding

variable {m d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

/-- Include compact manifolds in the order comparison under the
sectional curvature hypothesis of Theorem 6.2. -/
theorem orderBound_complete_of_sectional (ha : K.AtlasCompatible n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hs : K.SectionalLowerBound 0) (q : X) :
    OrderBound q (K.coordinates ha hd q).taylor := by
  by_cases h : CompactSpace X
  · let c := K.coordinates ha hd q
    intro f hf t ht
    by_contra! hv
    obtain ⟨M,_,hM⟩ := c.vanishing_bound (k := 1) f
      (fun b hb => hv b (by rw [show weight b = 0 by omega,Nat.cast_zero]; exact ht.1))
    have hzero : f.val q = 0 := norm_le_zero_iff.mp (by simpa using hM.self_of_nhds)
    have hh : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ,ℂ) f.val := f.property
    exact hf (Subtype.ext (funext fun y => (hh.apply_eq_of_compactSpace y q).trans hzero))
  let : NoncompactSpace X := not_compactSpace_iff.mp h
  exact K.orderBound ha hc hd ((K.sectionalLowerBound_iff 0).mp hs) q

/-- The space at any real exponent is finite. Its cardinal rank is
bounded by the exact Euclidean value, including when the order is zero. -/
theorem growth_rank_real (ha : K.AtlasCompatible n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hs : K.SectionalLowerBound 0) (p : X) {a : ℝ} (ha' : 0 ≤ a) :
    FiniteDimensional ℂ (realGrowth (holomorphicAlgebra n) p a) ∧
    Module.rank ℂ (realGrowth (holomorphicAlgebra n) p a) ≤ ↑(N₁ n ⌊a⌋₊) := by
  have hi := (K.coordinates ha hd p).realPoincareSiegelPolynomial_injective
    (K.orderBound_complete_of_sectional ha hc hd hs p) ha'
  let hfin := FiniteDimensional.of_injective _ hi
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_degree_le,Fintype.card_fin] at h
  refine ⟨hfin,?_⟩
  rw [← Module.finrank_eq_rank]
  exact Nat.cast_le.mpr h

/-- Cardinal version of Theorem 6.2. The equality criterion applies to
positive integer orders. -/
theorem theorem_6_2_rank (ha : K.AtlasCompatible n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hs : K.SectionalLowerBound 0) (hpos : 1 ≤ d) (p : X) :
    FiniteDimensional ℂ (O n p d) ∧ Module.rank ℂ (O n p d) ≤ ↑(N₁ n d) ∧
      (Module.rank ℂ (O n p d) = ↑(N₁ n d) ↔ FlatAt n p) := by
  let hfin : FiniteDimensional ℂ (O n p d) :=
    (K.orderBound_complete_of_sectional ha hc hd hs p).finite d
  refine ⟨hfin,?_⟩
  rw [← Module.finrank_eq_rank,Nat.cast_le,Nat.cast_inj]
  exact K.theorem_6_2 ha (K.real_dimension_of_atlas ha p) hc hd
    ((K.sectionalLowerBound_iff 0).mp hs) hpos p

/-- Theorems 1.5, 1.6, 1.8 and 1.9 with cardinal dimensions. The
hypothesis of each rigidity implication only asks for one positive order.
The order and center for either implication may be chosen independently. -/
theorem rigidity_by_rank [MeasurableSpace X] [BorelSpace X]
    (ha : K.AtlasCompatible n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) :
    (∀ (p : X) (d : ℕ), FiniteDimensional ℂ (O n p d) ∧
      Module.rank ℂ (O n p d) ≤ ↑(N₁ n d) ∧
      (1 ≤ d → (Module.rank ℂ (O n p d) = ↑(N₁ n d) ↔ FlatAt n p))) ∧
    ((∃ (p : X) (d : ℕ), 1 ≤ d ∧ ↑(N₂ n d + 1) ≤ Module.rank ℂ (O n p d)) →
      SimplyConnectedSpace X ∧ ∀ q : X, FlatAt n q) ∧
    ((∃ (p : X) (d : ℕ), 1 ≤ d ∧ ↑(N₃ n d + 1) ≤ Module.rank ℂ (O n p d)) →
      MaximalVolumeGrowth g.volumeMeasure n ∧ BiholomorphicToSpace n X) := by
  have hfin (q : X) (d : ℕ) : FiniteDimensional ℂ (O n q d) :=
    (K.orderBound_complete ha hc hd hb q).finite d
  refine ⟨fun p d => ?_,?_,?_⟩
  · let _ := hfin p d
    refine ⟨hfin p d,?_,fun hpos => ?_⟩
    · rw [← Module.finrank_eq_rank,Nat.cast_le]
      exact K.dimension_le_complete ha hc hd hb p d
    exact (K.theorem_6_2_rank ha hc hd (K.sectionalLowerBound_of_bisectional hb) hpos p).2.2
  · rintro ⟨p,d,hpos,hsize⟩
    let _ := hfin p d
    rw [← Module.finrank_eq_rank,Nat.cast_le] at hsize
    obtain ⟨hsc,hflat⟩ := (K.rigidity_theorems ha hc hd hb hpos p).2.2.1 hsize
    refine ⟨hsc,fun q => ?_⟩
    apply (K.rigidity_theorems ha hc hd hb hpos q).2.1.mp
    rw [O,growthSpace_center_eq _ q p]
    exact hflat.dimension d
  · rintro ⟨p,d,hpos,hsize⟩
    let _ := hfin p d
    rw [← Module.finrank_eq_rank,Nat.cast_le] at hsize
    exact (K.rigidity_theorems ha hc hd hb hpos p).2.2.2 hsize

end Liu.ParallelComplexStructure

end KahlerRigidity
