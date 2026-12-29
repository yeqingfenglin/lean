import CheegerColding.PackVertices
import CheegerColding.RegularTangent

/-!
# Hausdorff dimension of the singular strata

For each k the stratum consists of points where no proper tangent
splits off a Euclidean factor of dimension k+1. The bound uses a
single positive ordinary volume limit.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

variable {m : ℕ} {k : ℕ → ℝ} {K : ℝ}
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
  {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {o z : Y} {μ : Measure Y} {L : PointedLimit o X p}

theorem MeasuredLimit.flatBad_dimension [μ.IsOpenPosMeasure]
    (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (H : MeasuredLimit L (fun i => (M i).volume) μ) (l j : ℕ) :
    dimH (flatBad (l+1) j Y) ≤ (l:ℝ≥0∞) := by
  let _ := H.regular
  obtain ⟨hc,hu⟩ := H.ordinary_bounds M hk
  have hv (x : Y) : ∃ c : ℝ, 0 < c ∧
      Tendsto (fun r => μ.real (ball x r) / r^(m+1)) (𝓝[>] 0) (𝓝 c) := by
    obtain ⟨θ,hθ,_,_,ht⟩ := hc.density (by omega) x (hu x)
    have hp := euclideanUnitBallVolume_pos (m+1)
    refine ⟨_,mul_pos hθ.1 hp,(ht.mul_const _).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    field_simp
  by_contra! h
  obtain ⟨d,hl,hd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have hd' : (l:ℝ) < d := by exact_mod_cast hl
  obtain ⟨t,N,ht,hN,hN'⟩ := rank_packing_scale hd'
  obtain ⟨S⟩ := small_packing_of_dimension hd (fun x _ => hv x) ht hN
  exact hN'.not_ge (S.rank_bound ht hm M hk H)

theorem MeasuredLimit.stratum_dimension [μ.IsOpenPosMeasure]
    (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (H : MeasuredLimit L (fun i => (M i).volume) μ) (l : ℕ) :
    dimH (stratum l Y) ≤ (l:ℝ≥0∞) := by
  refine (dimH_mono (L.stratum_cover hm M hk l)).trans ?_
  rw [dimH_iUnion]
  exact iSup_le (H.flatBad_dimension hm M hk l)

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem PointedLimit.stratum_dimension (L : PointedLimit o X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    {a : ℝ} (ha : 0 < a) (hnc : ∀ᶠ i in atTop, a ≤ (M i).volume.real (ball (p i) 1))
    (l : ℕ) : dimH (stratum l Y) ≤ (l:ℝ≥0∞) := by
  let _ : MeasurableSpace Y := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  obtain ⟨φ,μ,hφ,⟨H⟩,_,_,h₁,_,_⟩ := L.raw_volume M hk
  let _ := (h₁ _ ha hnc).2
  exact H.stratum_dimension hm (fun i => M (φ i)) (fun i => hk _) l

end CheegerColding