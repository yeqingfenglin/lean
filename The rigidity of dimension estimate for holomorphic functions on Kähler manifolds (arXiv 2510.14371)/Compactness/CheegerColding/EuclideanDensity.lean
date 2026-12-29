import CheegerColding.EuclideanVolume

/-!
# Full-dimensional Euclidean tangents detect noncollapse

The smooth diagonal and the Euclidean volume theorem apply even if the
original sequence collapses. Agreement of the two volume limits forces
density one, and hence rules out collapse.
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

theorem MeasuredLimit.ordinary_bounds (M : ∀ i, RicciModel m (k i) (X i))
    (hk : ∀ i, k i ≤ K) (H : MeasuredLimit L (fun i => (M i).volume) μ) :
    RelativeVolumeComparison μ (modelVolume (m+1) (K^2)) ∧
    ∀ y : Y, ∀ r : ℝ, 0 < r → μ.real (ball y r) ≤ modelVolume (m+1) (K^2) r := by
  let _ : ∀ i, ProperSpace (X i) := fun i => (M i).proper
  have hc := continuous_modelVolume (m+1) (K^2)
  have hp (r : ℝ) (hr : 0 < r) : 0 < modelVolume (m+1) (K^2) r :=
    modelVolume_pos (by omega) (sq_nonneg K) hr
  have hb := Eventually.of_forall (f := atTop) fun i => (M i).bishop_gromov (hk i)
  refine ⟨H.relative_comparison hc hp hb,fun y r hr => ?_⟩
  have ht := (H.ball_volume_tendsto hc hp hb y (fun i => L.sample i y) (by simp)
    hr _ tendsto_const_nhds).1
  exact le_of_tendsto ht (Eventually.of_forall fun i => (M i).volume_le_model (hk _) _ hr)

variable {T : Type*} [MetricSpace T] {v : T}

theorem TangentAt.density_eq_one (A : TangentAt z v) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (H : MeasuredLimit L (fun i => (M i).volume) μ)
    (e : T ≃ᵢ EuclideanSpace ℝ (Fin (m+1))) {θ : ℝ}
    (hθ : Tendsto (volumeRatio (m+1) K μ z) (𝓝[>] 0) (𝓝 θ)) : θ = 1 := by
  obtain ⟨Z,d,b,hb,q,κ,N,hκ,⟨P⟩,hvol⟩ := A.smooth_volume M hk H hθ
  have hv := tendsto_nhds_unique (hvol 1 zero_lt_one) (P.euclidean_volume hm N hκ e zero_lt_one)
  rw [one_pow,mul_one] at hv
  exact mul_right_cancel₀ (euclideanUnitBallVolume_pos _).ne' (hv.trans (one_mul _).symm)

theorem TangentAt.euclidean_density (A : TangentAt z v) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (H : MeasuredLimit L (fun i => (M i).volume) μ)
    (e : T ≃ᵢ EuclideanSpace ℝ (Fin (m+1))) :
    Tendsto (volumeRatio (m+1) K μ z) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun r => μ.real (ball z r) / (euclideanUnitBallVolume (m+1) * r^(m+1)))
      (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨hc,hu⟩ := H.ordinary_bounds M hk
  have hn : 1 ≤ m+1 := by omega
  have hb : BddAbove (volumeRatio (m+1) K μ z '' Ioi 0) := by
    refine ⟨1,?_⟩
    rintro _ ⟨r,hr,rfl⟩
    exact (div_le_one (modelVolume_pos hn (sq_nonneg K) hr)).mpr (hu z r hr)
  have ht := (hc.antitone_ratio hn z).tendsto_nhdsGT hb
  rw [A.density_eq_one hm M hk H e ht] at ht
  exact ⟨ht,ratio_to_euclidean (V := fun r => μ.real (ball z r)) hn K ht⟩

theorem vanishing_subsequence {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (h : ¬∃ v : ℝ, 0 < v ∧ ∀ᶠ i in atTop, v ≤ a i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 0) := by
  have hx (j : ℕ) : ∃ i, j ≤ i ∧ a i < 1/((j:ℝ)+1) := by
    by_contra! hh
    exact h ⟨_,by positivity,eventually_atTop.mpr ⟨j,hh⟩⟩
  choose u hu hu' using hx
  obtain ⟨ψ,hψ,hφ⟩ := strictMono_subseq_of_id_le hu
  have ht : Tendsto (a ∘ u) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun i => ha _) (fun i => (hu' i).le)
  exact ⟨_,hφ,ht.comp hψ.tendsto_atTop⟩

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem TangentAt.noncollapse (A : TangentAt z v) (L : PointedLimit o X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (e : T ≃ᵢ EuclideanSpace ℝ (Fin (m+1))) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ i in atTop, v ≤ (M i).volume.real (ball (p i) 1) := by
  by_contra h
  obtain ⟨φ,hφ,hzero⟩ := vanishing_subsequence (fun _ => measureReal_nonneg) h
  let _ := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  obtain ⟨ψ,μ,hψ,⟨H⟩,_,_,_,hz,_⟩ := (L.subseq hφ).raw_volume
    (fun i => M (φ i)) (fun i => hk (φ i))
  have hμ := hz hzero
  subst μ
  have ht : Tendsto (volumeRatio (m+1) K (0 : Measure Y) z) (𝓝[>] 0) (𝓝 0) := by
    unfold volumeRatio
    simp [Measure.real]
  exact zero_ne_one (A.density_eq_one hm (fun i => M (φ (ψ i))) (fun i => hk _) H e ht)

end CheegerColding
