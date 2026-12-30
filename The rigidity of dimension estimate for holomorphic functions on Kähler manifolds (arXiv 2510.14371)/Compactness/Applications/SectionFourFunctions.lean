import Applications.SectionFourIdentification

/-!
# Lemmas 4.1 and 4.3 in the function spaces of Section 2

A single subsequence and a single isometry work simultaneously for all
members of the limit space. The approximants lie in the given subspaces.
Their squares converge on the same charts and have growth at most 2d.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open PoincareMT Filter MeasureTheory Metric MvPolynomial
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding KahlerRigidity.CheegerColding.MixedLimit
open PaperMixed

variable {m n k d r : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X] [NoncompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "E" => Flat k

/-- The real version of Lemma 4.1 with the square conclusion of Lemma 4.3. -/
theorem lemma_4_1_real
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (B : BlowDown X (0 : E)) (p : ℕ → X)
    (V : ℕ → Submodule ℂ (X → ℂ)) (hV : ∀ i, V i ≤ O n (p i) d)
    (hr : ∀ i, r ≤ Module.finrank ℂ (V i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W : Submodule ℂ (E → ℂ),
      Module.finrank ℂ W = r ∧ W ≤ harmonicSpace k d ∧
      ∀ u ∈ W, u^2 ∈ harmonicSpace k (2*d) ∧
        ∃ f : ℕ → X → ℂ, (∀ i, f i ∈ V (φ i)) ∧
          (∀ i, (f i)^2 ∈ O n (p (φ i)) (2*d)) ∧
          B.ChartConvergence (IsometryEquiv.refl E) φ f u ∧
          B.ChartConvergence (IsometryEquiv.refl E) φ (fun i => (f i)^2) (u^2) := by
  obtain ⟨φ,hφ,W,hW,h,hs,_⟩ := K.lemma_4_1_and_4_3 ha hdim hc hd hb B p V hV hr
  exact ⟨φ,hφ,W,hW,h,hs⟩

local notation "Y" => SplitSpace (k-n) (2*n-k)
local notation "Z" => EuclideanSpace ℂ (Fin (k-n))
local notation "R" => EuclideanSpace ℝ (Fin (2*n-k))

/-- The mixed version of Lemmas 4.1 and 4.3. The functions are holomorphic
in the complex coordinates and harmonic in the real coordinates. -/
theorem lemma_4_1_mixed
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hk : n+1 ≤ k) (hk' : k < 2*n)
    (B : BlowDown X (0 : E)) (p : ℕ → X)
    (V : ℕ → Submodule ℂ (X → ℂ)) (hV : ∀ i, V i ≤ O n (p i) d)
    (hr : ∀ i, r ≤ Module.finrank ℂ (V i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (T : Y ≃ₗᵢ[ℝ] E) (W : Submodule ℂ (Z → R → ℂ)),
      Module.finrank ℂ W = r ∧ W ≤ mixedSpace (k-n) (2*n-k) d ∧
      ∀ u ∈ W, u^2 ∈ mixedSpace (k-n) (2*n-k) (2*d) ∧
        (∀ y, Differentiable ℂ (fun z => u z y)) ∧
        ∃ f : ℕ → X → ℂ, (∀ i, f i ∈ V (φ i)) ∧
          (∀ i, (f i)^2 ∈ O n (p (φ i)) (2*d)) ∧
          B.ChartConvergence T.toIsometryEquiv φ f (fun w => u w.fst w.snd) ∧
          B.ChartConvergence T.toIsometryEquiv φ (fun i => (f i)^2)
            (fun w => (u^2) w.fst w.snd) := by
  obtain ⟨φ,hφ,W,hW,_,hs,hT⟩ := K.lemma_4_1_and_4_3 ha hdim hc hd hb B p V hV hr
  obtain ⟨T,ht⟩ := hT hk hk'
  let L := (coordinatePullback T).toLinearMap
  let e := W.equivMapOfInjective L (coordinatePullback_injective T)
  refine ⟨φ,hφ,T,W.map L,e.finrank_eq.symm.trans hW,?_,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact (ht u hu).1
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨_,f,hf,hf',he,he'⟩ := hs u hu
  obtain ⟨_,hu',hz⟩ := ht u hu
  refine ⟨hu',hz,f,hf,hf',?_,?_⟩
  · exact he.reindex B T.toIsometryEquiv (fun _ => rfl)
  exact he'.reindex B T.toIsometryEquiv (fun _ => rfl)

/-- The dimension contradiction of Section 4.2 for a variable sequence
of subspaces and variable growth centers. -/
theorem dimension_bound_via_functions
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hk : k < 2*n) (B : BlowDown X (0 : E)) (p : ℕ → X)
    (V : ℕ → Submodule ℂ (X → ℂ)) (hV : ∀ i, V i ≤ O n (p i) d)
    (hr : ∀ i, r ≤ Module.finrank ℂ (V i)) :
    r ≤ N₃ n d := by
  by_cases hkn : k ≤ n
  · obtain ⟨_,_,W,hW,h,hs⟩ := K.lemma_4_1_real ha hdim hc hd hb B p V hV hr
    rw [← hW]
    exact (real_space_bound h (fun u hu => (hs u hu).1)).trans
      (Nat.choose_le_choose d (by omega : k-1+d ≤ n-1+d))
  obtain ⟨_,_,_,W,hW,h,hs⟩ :=
    K.lemma_4_1_mixed ha hdim hc hd hb (by omega) hk B p V hV hr
  have hbnd := mixed_space_bound (by omega : 0 < 2*n-k) h (fun u hu => (hs u hu).1)
  rw [show k-n+(2*n-k)=n by omega,hW] at hbnd
  exact hbnd

/-- The unrefined comparison of Section 4.1. No conjugation or
dimension estimates involving squares enter this inequality. -/
theorem dimension_below_liu_threshold
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hk : k < 2*n) (B : BlowDown X (0 : E)) (p : ℕ → X)
    (V : ℕ → Submodule ℂ (X → ℂ)) (hV : ∀ i, V i ≤ O n (p i) d)
    (hr : ∀ i, r ≤ Module.finrank ℂ (V i)) :
    r < liuThreshold n d := by
  have hx := (liuThreshold_le_iff (by omega : 0 < n) d (liuThreshold n d)).mp le_rfl
  by_cases hkn : k ≤ n
  · obtain ⟨_,_,W,hW,h,_⟩ := K.lemma_4_1_real ha hdim hc hd hb B p V hV hr
    let _ := harmonic_finite k d
    rw [← hW]
    exact (Submodule.finrank_mono h).trans_lt (hx _ (.inl ⟨k,hkn,hk,rfl⟩))
  obtain ⟨_,_,_,W,hW,h,_⟩ :=
    K.lemma_4_1_mixed ha hdim hc hd hb (by omega) hk B p V hV hr
  let _ := mixed_finite (k-n) (2*n-k) d
  rw [← hW]
  exact (Submodule.finrank_mono h).trans_lt (hx _ (.inr ⟨k,by omega,hk,rfl⟩))

end KahlerRigidity.Liu.ParallelComplexStructure
