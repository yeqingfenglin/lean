import KahlerRigidity.CheegerColding.MaximalVolume
import KahlerRigidity.CheegerColding.HolomorphicVolume
import Mathlib.Geometry.Manifold.Complex

/-! # The dimension threshold and uniform noncollapse at every center -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Filter MeasureTheory Metric
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding


section Compact

variable {X : Type*} [MetricSpace X] [ConnectedSpace X]
  {n d : ℕ} [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {p : X}

/-- The dimension threshold itself excludes the compact case. -/
theorem noncompact_of_threshold
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) : NoncompactSpace X := by
  apply not_compactSpace_iff.mp
  intro hc
  let _ : CompactSpace X := hc
  let E : O n p d →ₗ[ℂ] ℂ :=
    { toFun f := f.val p
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective E := by
    rw [injective_iff_map_eq_zero]
    intro f he
    have hf : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) f.val := f.property.1
    exact Subtype.ext (funext fun y => (hf.apply_eq_of_compactSpace y p).trans he)
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_self] at hh
  have hp : 0 < N₃ n d := Nat.choose_pos (Nat.le_add_left _ _)
  omega

end Compact

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}


/-- Theorem 1.8 with the binomial threshold written out. Noncompactness
and the lower bound on the real dimension are consequences. -/
theorem theorem_1_8
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d)) :
    MaximalVolumeGrowth g.volumeMeasure n := by
  let _ := noncompact_of_threshold hsize
  exact K.maximal_volume_growth ha (by omega) hdim hc hd hb hsize

/-- A common positive lower bound for all centers and radii, including
arbitrarily fast moving centers. -/
theorem uniform_volume_lower
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : X, ∀ r : ℝ, 0 < r →
      c * r^(2*n) ≤ (g.volumeMeasure (ball q r)).toReal := by
  obtain ⟨x,c,hc',hvol⟩ := K.theorem_1_8 ha hdim hc hd hb hsize
  have hf := volume_ball_ne_top hc hd
  have bg := (measureContraction_of_ricci D (Nat.succ_pos _) hdim hc hd
    (K.ricci_nonneg hb)).bishopGromov hf
  refine ⟨c / 2^(2*n),by positivity,fun q r hr => ?_⟩
  let R := r + dist x q
  have hR : 0 < R := add_pos_of_pos_of_nonneg hr dist_nonneg
  have hl : c ≤ volumeRatio g.volumeMeasure n x R :=
    (le_div_iff₀ (pow_pos hR _)).mpr (hvol R hR)
  have hs := volumeRatio_le_of_center_shift (n := n) (x := x) hR (by norm_num : (0:ℝ) < 2)
    (hf q (2*R) (by positivity)) (by unfold R; linarith)
  apply (le_div_iff₀ (pow_pos hr (2*n))).mp
  change c / 2^(2*n) ≤ volumeRatio g.volumeMeasure n q r
  refine le_trans ?_ (bg q hr (by positivity : 0 < 2*R) (by unfold R; linarith [dist_nonneg (x := x) (y := q)]))
  rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^(2*n)),mul_comm]
  exact hl.trans hs

/-- The absolute lower bound requested by the metric argument follows
even without a comparison map. -/
theorem euclidean_volume_lower
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    EuclideanVolumeLower g.volumeMeasure n (0 : Flat (2*n)) := by
  obtain ⟨c,hc',hl⟩ := K.uniform_volume_lower ha hdim hc hd hb hsize
  exact ⟨1,1,c,one_pos,one_pos,hc',fun f r hr _ =>
    (le_div_iff₀ (pow_pos hr _)).mpr (hl _ r hr)⟩

/-- Theorem 1.9 reduced to uniformization alone. -/
theorem theorem_1_9_of_uniformization
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (uniformization : MaximalVolumeGrowth g.volumeMeasure n → BiholomorphicToSpace n X)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d)) :
    BiholomorphicToSpace n X :=
  uniformization (K.theorem_1_8 ha hdim hc hd hb hsize)

end KahlerRigidity.Liu.ParallelComplexStructure
