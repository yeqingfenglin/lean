import Applications.SectionFourDimension
import Applications.SectionFourFunctions
import KahlerRigidity.AtlasDimension
import KahlerRigidity.CoverMetric

/-!
# Maximal volume growth from the two dimension comparisons in Section 4

First prove Liu's criterion using the dimensions of the ambient limit
spaces. Then use the intersections with their conjugates for the sharp
one-order threshold. Both arguments use measured Euclidean limits.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open PoincareMT Filter MeasureTheory Metric MvPolynomial
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding KahlerRigidity.PaperMixed

section

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

/-- Remark 4.2 from Lemma 4.1 and the original dimension comparison. -/
theorem remark_4_2_via_limits {p : X}
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : liuThreshold n d ≤ Module.finrank ℂ (O n p d)) :
    MaximalVolumeGrowth g.volumeMeasure n := by
  have hn : 0 < n := by omega
  have hs : N₃ n d + 1 ≤ liuThreshold n d := by
    rcases Nat.eq_zero_or_pos d with rfl|hpos
    · exact (liuThreshold_zero hn).2.ge
    exact (liuThreshold_gap hn hpos).2.le
  let _ := noncompact_of_threshold (hs.trans hsize)
  by_contra hneg
  obtain ⟨k,hk,B,_⟩ := K.collapsed_measured_limit_paper hdim hc hd hb p hneg
  have hlt := K.dimension_below_liu_threshold ha hdim hc hd hb hk B (fun _ => p)
    (fun _ => O n p d) (d:=d) (fun _ => le_rfl) (fun _ => le_rfl)
  exact hlt.not_ge hsize

/-- Theorem 1.7 by the argument of Section 4.1, with an explicit cutoff
that depends only on the dimension and the growth constant. -/
theorem theorem_1_7_paper
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) :
    ∀ c : ℝ, 0 < c → ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ p : X,
      c * (d : ℝ)^n ≤ (Module.finrank ℂ (O n p d) : ℝ) →
        MaximalVolumeGrowth g.volumeMeasure n := by
  intro c hpos
  refine ⟨⌊2^n / c⌋₊ + 1,Nat.succ_pos _,?_⟩
  intro d hd₀ p hsize
  have hn : 0 < n := by omega
  have hpos' : 0 < d := by omega
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hpos'
  have hlt : 2^n < c * (d : ℝ) :=
    (div_lt_iff₀' hpos).mp ((Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hd₀))
  apply K.remark_4_2_via_limits (p:=p) (d:=d) ha hdim hc hd hb
  rw [liuThreshold_eq hn,← Nat.lt_iff_add_one_le]
  apply Nat.cast_lt (α:=ℝ) |>.mp
  refine lt_of_lt_of_le ?_ hsize
  calc
    _ ≤ (2:ℝ)^n * (d:ℝ)^(n-1) := by exact_mod_cast difference_bound n hpos'
    _ < c*d * (d:ℝ)^(n-1) := mul_lt_mul_of_pos_right hlt (by positivity)
    _ = _ := by rw [mul_assoc,← pow_succ',Nat.sub_add_cancel hn]

end

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

/-- Theorem 1.8, including the three cases in Section 4.2. The real
dimension is inferred from the compatible atlases. -/
theorem theorem_1_8_paper (ha : K.AtlasCompatible n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    MaximalVolumeGrowth g.volumeMeasure n := by
  let _ := noncompact_of_threshold hsize
  have hdim := K.real_dimension_of_atlas ha p
  cases m with
  | zero =>
    have : n = 0 := by omega
    subst n
    let _ : Subsingleton X := point_of_dimension_zero (n := 0) rfl
    exact (not_compactSpace_iff.mpr (noncompact_of_threshold hsize) inferInstance).elim
  | succ m =>
    by_contra hneg
    obtain ⟨k,hk,B,_⟩ := K.collapsed_measured_limit_paper hdim hc hd hb p hneg
    have hbound := K.dimension_bound_via_functions ha hdim hc hd hb hk B (fun _ => p)
      (fun _ => O n p d) (d:=d) (fun _ => le_rfl) (fun _ => le_rfl)
    exact Nat.not_succ_le_self _ (hsize.trans hbound)

end KahlerRigidity.Liu.ParallelComplexStructure
