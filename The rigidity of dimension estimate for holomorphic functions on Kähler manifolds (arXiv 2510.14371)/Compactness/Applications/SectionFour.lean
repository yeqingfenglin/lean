import Applications.MixedLimitRescale
import Applications.KahlerFamilies
import KahlerRigidity.VaryingLimits
import KahlerRigidity.MixedLaplacian

/-!
# The proof of Theorem 1.8 by conjugation

Use the common Euclidean limit from measured compactness. The approximants
for a polynomial and its square give both differential equations on one
real plane. This permits the two coordinate cases and the intersection
calculation of Section 4.2.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open PoincareMT Filter MeasureTheory Metric MvPolynomial
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding KahlerRigidity.CheegerColding.MixedLimit

variable {m n k d r : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

/-- A collapsed limit bounds the dimension of any sequence of subspaces
at one fixed order, including the full growth space. -/
theorem dimension_bound_via_conjugation [NoncompactSpace X]
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hk : k < 2*n) (B : BlowDown X (0 : Flat k)) (p : X)
    (V : ℕ → Submodule ℂ (X → ℂ)) (hV : ∀ i, V i ≤ O n p d)
    (hr : ∀ i, r ≤ Module.finrank ℂ (V i)) :
    r ≤ (n-1+d).choose d := by
  obtain ⟨φ,hφ,W,hW,_,hP⟩ := K.varying_holomorphic_limit ha hdim hc hd hb B p V hV hr
  let _ : ProperSpace X := proper_of_complete hc hd
  have hm : 0 < m := by omega
  obtain ⟨ht,hg⟩ := K.estimates ha hm hc hd hb
  obtain ⟨S,hS⟩ := fixed_source_compression (K.ricciSource hc hd hb) K hm hdim B φ hφ hg ht
    (fun _ hf => K.smooth_and_linear ha hf)
  rw [← hW]
  refine compressed_space_bound (S := S) hk (fun P hp => (hP P hp).1) ?_
  intro P hp
  obtain ⟨_,_,_,f,hf,hs,hl,hls⟩ := hP P hp
  exact ⟨hS _ f p d (fun i => hV _ (hf i)) hl,
    hS _ (fun i => (f i)^2) p (2*d) hs hls⟩

/-- Theorem 1.8 following Section 4.2, using the conjugation
argument on the mixed harmonic polynomial space. -/
theorem theorem_1_8_section_four {p : X}
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d)) :
    MaximalVolumeGrowth g.volumeMeasure n := by
  let _ := noncompact_of_threshold hsize
  by_contra hneg
  obtain ⟨k,hk,B,_⟩ := K.collapsed_measured_limit hdim hc hd hb p hneg
  have hbound := K.dimension_bound_via_conjugation ha hdim hc hd hb hk B p
    (fun _ => O n p d) (d := d) (fun _ => le_rfl) (fun _ => le_rfl)
  exact Nat.not_succ_le_self _ (hsize.trans hbound)

end KahlerRigidity.Liu.ParallelComplexStructure
