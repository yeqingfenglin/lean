import CheegerColding.FlatAtDensity
import CheegerColding.SingularSet

/-!
# Euclidean tangents of maximal splitting rank, including collapse
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

variable {Y : Type*} [MetricSpace Y] {o x : Y}
  {m l : ℕ} {k : ℕ → ℝ} {K : ℝ}
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {p : ∀ i, X i}

theorem TangentAt.splits_lines {T : Type*} [MetricSpace T] [ProperSpace T] {v : T}
    (A : TangentAt x v) (L : PointedLimit o X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K) :
    SplitsLines T := by
  intro γ hγ
  obtain ⟨e,he,_⟩ := A.splitting L hm M hk hγ
  exact ⟨e,he⟩

theorem SplitsEuclidean.le_dimension {T : Type*} [MetricSpace T] {j : ℕ}
    (h : SplitsEuclidean j T) (v : T) : ↑j ≤ dimH (univ : Set T) := by
  obtain ⟨f,hf,_⟩ := h.hasFlat v
  have hs := dimH_mono (subset_univ (f '' univ))
  rwa [hf.dimH_image,Real.dimH_univ_eq_finrank,finrank_euclideanSpace_fin] at hs

def HasSplittingTangent (j : ℕ) (x : Y) : Prop :=
  ∃ (T : Type) (_ : MetricSpace T) (_ : ProperSpace T) (v : T),
    Nonempty (TangentAt x v) ∧ SplitsEuclidean j T

theorem stratum_iff_no_splitting : x ∈ stratum l Y ↔ ¬ HasSplittingTangent (l+1) x := by
  constructor
  · rintro h ⟨T,d,ht,v,⟨A⟩,hs⟩
    exact h T v A hs
  · exact fun h T d ht v A hs => h ⟨T,d,ht,v,⟨A⟩,hs⟩

variable [ProperSpace Y]

theorem PointedLimit.maximal_tangent (L : PointedLimit o X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K) (x : Y) :
    ∃ j : ℕ, j ≤ m+1 ∧ x ∈ stratum j Y ∧ HasSplittingTangent j x := by
  have h0 : HasSplittingTangent 0 x := by
    obtain ⟨T,d,v,ht,_,⟨A⟩⟩ := L.exists_tangent M hk x
    let _ := ht
    exact ⟨T,d,ht,v,⟨A⟩,((A.splits_lines L hm M hk).splitsEuclidean_iff v).mpr (hasFlat_zero v)⟩
  have aux (n : ℕ) (hn : x ∈ stratum n Y) :
      ∃ j : ℕ, j ≤ n ∧ x ∈ stratum j Y ∧ HasSplittingTangent j x := by
    induction n with
    | zero => exact ⟨0,le_rfl,hn,h0⟩
    | succ n ih =>
      by_cases hs : HasSplittingTangent (n+1) x
      · exact ⟨_,le_rfl,hn,hs⟩
      obtain ⟨j,hj,hj',h⟩ := ih (stratum_iff_no_splitting.mpr hs)
      exact ⟨j,Nat.le_succ_of_le hj,hj',h⟩
  apply aux
  intro T _ _ v A h
  have hn := (h.le_dimension v).trans (A.dimension_le L M hk univ)
  exact Nat.not_succ_le_self (m+1) (by exact_mod_cast hn)

variable [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y}
  [IsFiniteMeasureOnCompacts μ] [IsUnifLocDoublingMeasure μ]

theorem PointedLimit.ae_maximal_tangent_rigidity (L : PointedLimit o X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K) :
    ∀ᵐ x ∂μ, ∀ j : ℕ, x ∈ stratum j Y → ∀ (T : Type) [MetricSpace T] [ProperSpace T]
      (v : T), TangentAt x v → SplitsEuclidean j T →
        Nonempty (T ≃ᵢ EuclideanSpace ℝ (Fin j)) := by
  have he := ae_all_iff.mpr fun j : ℕ => ae_all_iff.mpr fun l : ℕ =>
    ae_denseInTangents (μ := μ) (flatBad (j+1) l Y)
  filter_upwards [he] with x hx j hj T _ _ v A hs
  obtain ⟨l,hl⟩ := mem_iUnion.mp (L.stratum_cover hm M hk j hj)
  exact hs.of_no_localFlat (A.limit.hasSegments fun _ =>
    Rescaling.hasSegments (L.hasSegments fun i => (M i).hasSegments) _) v
      ((hx j l hl).no_local_flat A)

theorem PointedLimit.ae_euclidean_tangent (L : PointedLimit o X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K) :
    ∀ᵐ x ∂μ, ∃ j : ℕ, j ≤ m+1 ∧ x ∈ stratum j Y ∧
      Nonempty (TangentAt x (0 : EuclideanSpace ℝ (Fin j))) := by
  filter_upwards [L.ae_maximal_tangent_rigidity (μ := μ) hm M hk] with x hx
  obtain ⟨j,hj,hj',T,d,ht,v,⟨A⟩,hs⟩ := L.maximal_tangent hm M hk x
  let _ := ht
  obtain ⟨e⟩ := hx j hj' T v A hs
  let f := (IsometryEquiv.addRight (e v)).trans e.symm
  have hf : f 0 = v := by change e.symm (0 + e v) = v; simp
  exact ⟨j,hj,hj',⟨⟨A.scale,A.vanishes,A.limit.relabel f hf⟩⟩⟩

end CheegerColding