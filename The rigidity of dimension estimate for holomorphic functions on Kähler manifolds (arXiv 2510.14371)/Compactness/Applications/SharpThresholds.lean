import Applications.RigidityTheorems
import KahlerRigidity.CompactFactorSharpness
import KahlerRigidity.ExampleConnectionSharpness

/-!
# Optimality of the thresholds in Sections 1 and 5

For each positive dimension and integral growth order, characterize
every integer bound sufficient for each conclusion. The necessity
proofs test the universal statements on the complete metrics from the
paper. Sufficiency uses the splitting, compactness and uniformization
proofs for the full geometric class.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000

open PoincareMT MeasureTheory
open scoped Manifold Bundle Topology ContDiff ENNReal

namespace KahlerRigidity

open Liu.ParallelComplexStructure

/-- For every compatible complete metric, dimension at least k at one
point forces a pointed biholomorphic isometry. -/
def ForcesFlat (n d k : ℕ) : Prop :=
  ∀ {m : ℕ} {X : Type} [MetricSpace X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
    {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : Liu.ParallelComplexStructure D),
    K.AtlasCompatible n → MetricComplete g → (∀ x y, dist x y = (g.edist x y).toReal) →
      K.NonnegativeBisectional → ∀ p : X, k ≤ Module.finrank ℂ (O n p d) → FlatAt n p

/-- The same bound suffices for the growth of Riemannian ball volumes. -/
def ForcesMaximalVolume (n d k : ℕ) : Prop :=
  ∀ {m : ℕ} {X : Type} [MetricSpace X] [ConnectedSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
    {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : Liu.ParallelComplexStructure D),
    K.AtlasCompatible n → MetricComplete g → (∀ x y, dist x y = (g.edist x y).toReal) →
      K.NonnegativeBisectional → ∀ p : X, k ≤ Module.finrank ℂ (O n p d) →
        MaximalVolumeGrowth g.volumeMeasure n

/-- The same bound suffices for biholomorphism with affine space. -/
def ForcesBiholomorphism (n d k : ℕ) : Prop :=
  ∀ {m : ℕ} {X : Type} [MetricSpace X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
    {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : Liu.ParallelComplexStructure D),
    K.AtlasCompatible n → MetricComplete g → (∀ x y, dist x y = (g.edist x y).toReal) →
      K.NonnegativeBisectional → ∀ p : X, k ≤ Module.finrank ℂ (O n p d) →
        BiholomorphicToSpace n X

variable {n d k : ℕ}

/-- The dimension gap and the attaining metric in Proposition 5.1
give exactly the first threshold. -/
theorem forcesFlat_iff (hn : 1 ≤ n) (hd : 1 ≤ d) :
    ForcesFlat n d k ↔ N₂ n d + 1 ≤ k := by
  constructor
  · intro H
    by_contra! h
    obtain ⟨X,hX,hc,_,ar,hr,ac,hi,g,D,K,ha,hm,he,hb,_,_,hex⟩ :=
      ExampleMetric.ProductGeometry.sharpness hn hd
    let p := Classical.choice (inferInstance : Nonempty X)
    obtain ⟨hdim,hne⟩ := hex p
    apply hne
    apply H K ha hm he hb p
    rw [hdim]
    omega
  intro hk m X _ _ _ _ _ _ g D K ha hm he hb p hsize
  exact (K.theorem_1_6_paper ha hm he hb hn hd (hk.trans hsize)).2

open CompactFactor.ProjectiveLine

/-- The product in Remark 1.10 rules out every smaller threshold for
both conclusions, using the same point and the same growth space. -/
private theorem sharp_product (hn : 1 ≤ n) (hk : k ≤ N₃ n d) :
    ¬ForcesMaximalVolume n d k ∧ ¬ForcesBiholomorphism n d k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  let c := ExampleMetric.ProductGeometry.coordinates (Fin m)
  let _ := realAtlas c
  let _ := realManifold c
  let _ := coordinateAtlas m
  let _ := (globalMetric c).toMetricSpace
  obtain ⟨hi,hc,_,ha,hb,hm,he,hdim,hnb,hnv⟩ := intrinsic_sharpness m
  let p : CompactFactor.Base m × OnePoint ℂ := (0,OnePoint.infty)
  have hsize : k ≤ Module.finrank ℂ (O (m+1) p d) := by rw [hdim]; exact hk
  constructor
  · intro H
    exact hnv (H (globalStructure c) ha hm he hb p hsize)
  · intro H
    exact hnb (H (globalStructure c) ha hm he hb p hsize)

theorem forcesMaximalVolume_iff (hn : 1 ≤ n) :
    ForcesMaximalVolume n d k ↔ N₃ n d + 1 ≤ k := by
  constructor
  · intro H
    by_contra! h
    exact (sharp_product hn (show k ≤ N₃ n d by omega)).1 H
  intro hk m X _ _ _ _ _ _ _ _ g D K ha hm he hb p hsize
  exact K.theorem_1_8_paper ha hm he hb (hk.trans hsize)

theorem forcesBiholomorphism_iff (hn : 1 ≤ n) :
    ForcesBiholomorphism n d k ↔ N₃ n d + 1 ≤ k := by
  constructor
  · intro H
    by_contra! h
    exact (sharp_product hn (show k ≤ N₃ n d by omega)).2 H
  intro hk m X _ _ _ _ _ _ g D K ha hm he hb p hsize
  exact K.theorem_1_9 ha hm he hb (hk.trans hsize)

private theorem least_of_threshold {P : ℕ → Prop} {a : ℕ}
    (h : ∀ k : ℕ, P k ↔ a ≤ k) :
    IsLeast {k : ℕ | P k} a :=
  ⟨(h a).mpr le_rfl, fun k hk => (h k).mp hk⟩

/-- The three optimality assertions of Section 1 at a fixed order. -/
theorem sharp_thresholds (hn : 1 ≤ n) (hd : 1 ≤ d) :
    IsLeast {k : ℕ | ForcesFlat n d k} (N₂ n d + 1) ∧
    IsLeast {k : ℕ | ForcesMaximalVolume n d k} (N₃ n d + 1) ∧
    IsLeast {k : ℕ | ForcesBiholomorphism n d k} (N₃ n d + 1) :=
  ⟨least_of_threshold (fun _ => forcesFlat_iff hn hd),
    least_of_threshold (fun _ => forcesMaximalVolume_iff hn),
    least_of_threshold (fun _ => forcesBiholomorphism_iff hn)⟩

end KahlerRigidity
