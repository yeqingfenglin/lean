import KahlerRigidity.CheegerColding.WeakVolume

/-!
# Normalizing the limiting measure

Asymptotic proportionality on pairs of nonnegative tests determines the
limit up to a constant. The mass of the source unit ball determines that
constant by approximation with upper and lower continuous cutoffs.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding.BlowDown

open Filter MeasureTheory Metric
open scoped Topology

private theorem tendsto_of_proportional_cutoffs
    {B v : ℝ} (hB : 0 ≤ B) (hv : 0 < v)
    {a : ℕ → ℝ} {l u : ℕ → ℕ → ℝ} {L U : ℕ → ℝ}
    (hsq : ∀ m, ∀ᶠ i in atTop, l m i ≤ 1 ∧ 1 ≤ u m i)
    (hl : Tendsto L atTop (𝓝 v)) (hu : Tendsto U atTop (𝓝 v))
    (hpl : ∀ m, Tendsto (fun i => a i * L m - l m i * B) atTop (𝓝 0))
    (hpu : ∀ m, Tendsto (fun i => a i * U m - u m i * B) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 (v⁻¹ * B)) := by
  rw [← div_eq_inv_mul]
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨m, hm, hm'⟩ := (((hu.const_mul p).eventually
      (gt_mem_nhds ((lt_div_iff₀ hv).mp hp))).and (hu.eventually (lt_mem_nhds hv))).exists
    change p * U m < B at hm
    filter_upwards [(hpu m).eventually (lt_mem_nhds (sub_neg.mpr hm)), hsq m] with i hi h
    change p * U m - B < a i * U m - u m i * B at hi
    exact (mul_lt_mul_iff_left₀ hm').mp (by linarith [le_mul_of_one_le_left hB h.2])
  · intro p hp
    obtain ⟨m, hm, hm'⟩ := (((hl.const_mul p).eventually
      (lt_mem_nhds ((div_lt_iff₀ hv).mp hp))).and (hl.eventually (lt_mem_nhds hv))).exists
    change B < p * L m at hm
    filter_upwards [(hpl m).eventually (gt_mem_nhds (sub_pos.mpr hm)), hsq m] with i hi h
    change a i * L m - l m i * B < p * L m - B at hi
    exact (mul_lt_mul_iff_left₀ hm').mp (by linarith [mul_le_of_le_one_left hB h.1])

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {k : ℕ}
variable (D : BlowDown X (0 : EuclideanSpace ℝ (Fin k))) {μ : Measure X}

private theorem compact_of_supported {F : EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ} (hs : tsupport F ⊆ ball 0 L) :
    IsCompact (tsupport F) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) L).of_isClosed_subset (isClosed_tsupport F)
    (hs.trans ball_subset_closedBall)

/-- Once a fixed test is supported strictly inside a ball, any fixed larger
radius gives the same source integral eventually. -/
theorem source_integral_stable {L R : ℝ} (hL : 0 < L) (hLR : L ≤ R)
    {F : EuclideanSpace ℝ (Fin k) → ℝ} (hs : tsupport F ⊆ ball 0 L) :
    ∀ᶠ i in atTop, (∫ y in D.sourceBall i 0 R, F (D.coordinates i y) ∂μ) =
      ∫ y in D.sourceBall i 0 L, F (D.coordinates i y) ∂μ := by
  obtain ⟨δ, hδ, hb⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ tsupport F, dist z 0 + δ < L := by
    by_cases hn : (tsupport F).Nonempty
    · obtain ⟨z, hz, hmax⟩ := (compact_of_supported hs).exists_isMaxOn hn
        (continuous_id.dist (continuous_const (y := (0 : EuclideanSpace ℝ (Fin k))))).continuousOn
      have h := mem_ball.mp (hs hz)
      refine ⟨(L - dist z 0) / 2, by linarith, fun w hw => ?_⟩
      have : dist w 0 ≤ dist z 0 := hmax hw
      linarith
    · exact ⟨1, zero_lt_one, fun w hw => (hn ⟨w, hw⟩).elim⟩
  have hR := hL.trans_le hLR
  filter_upwards [D.coordinate_dist 0 hR (by simpa using hR.le) hδ] with i hi
  have hsub : D.sourceBall i 0 L ⊆ D.sourceBall i 0 R :=
    ball_subset_ball (mul_le_mul_of_nonneg_left hLR (D.pos i).le)
  rw [← integral_indicator (show MeasurableSet (D.sourceBall i 0 R) from measurableSet_ball),
    ← integral_indicator (show MeasurableSet (D.sourceBall i 0 L) from measurableSet_ball)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : y ∈ D.sourceBall i 0 L
  · rw [Set.indicator_of_mem (hsub h), Set.indicator_of_mem h]
  rw [Set.indicator_of_notMem h]
  by_cases h' : y ∈ D.sourceBall i 0 R
  · rw [Set.indicator_of_mem h']
    by_contra hn
    have hx := hb _ (subset_closure (show D.coordinates i y ∈ Function.support F from hn))
    apply h
    change dist y (D.sample i 0) < D.scale i * L
    rw [mul_comm, ← div_lt_iff₀ (D.pos i)]
    linarith [(abs_le.mp (hi y h')).2]
  · exact Set.indicator_of_notMem h' _

/-- The unit-ball normalization fixes the constant in asymptotic proportionality
of integrals of nonnegative compactly supported tests. -/
theorem weakVolume_of_proportional
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤)
    (hp : ∀ x r, 0 < r → 0 < μ (ball x r))
    (hprop : ∀ (L : ℝ), 0 < L → ∀ F G : EuclideanSpace ℝ (Fin k) → ℝ,
      Continuous F → Continuous G → (∀ z, 0 ≤ F z) → (∀ z, 0 ≤ G z) →
      tsupport F ⊆ ball 0 L → tsupport G ⊆ ball 0 L →
      Tendsto (fun i => (μ.real (D.sourceBall i 0 1))⁻¹ *
        (∫ y in D.sourceBall i 0 L, F (D.coordinates i y) ∂μ) * (∫ z, G z) -
        (μ.real (D.sourceBall i 0 1))⁻¹ *
        (∫ y in D.sourceBall i 0 L, G (D.coordinates i y) ∂μ) * (∫ z, F z))
        atTop (𝓝 0)) :
    D.WeakVolume μ D.coordinates := by
  intro L hL G hG hs
  let A (R : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ) (i : ℕ) :=
    (μ.real (D.sourceBall i 0 1))⁻¹ * ∫ y in D.sourceBall i 0 R, F (D.coordinates i y) ∂μ
  let v := volume.real (ball (0 : EuclideanSpace ℝ (Fin k)) 1)
  have hv : 0 < v :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_ne_top
  let R := 2 + ‖(0 : EuclideanSpace ℝ (Fin k))‖ + 1 + 1
  have hR : 0 < R := by unfold R; positivity
  let χ (s : ℝ) (m : ℕ) (z : EuclideanSpace ℝ (Fin k)) := cutoff 0 1 s m z * 1
  have hsqueeze (m : ℕ) :
      ∀ᶠ i in atTop, A R (χ (-1) m) i ≤ 1 ∧ 1 ≤ A R (χ 2 m) i := by
    filter_upwards [D.source_squeeze hf 0 zero_lt_one (G := fun _ => 1)
      continuous_const (fun _ => zero_le_one) m] with i hi
    have hμ : 0 < μ.real (D.sourceBall i 0 1) :=
      ENNReal.toReal_pos (hp _ _ (mul_pos (D.pos i) zero_lt_one)).ne'
        (hf _ _ (mul_pos (D.pos i) zero_lt_one))
    have h₁ : (∫ _ in D.sourceBall i 0 1, (1 : ℝ) ∂μ) = μ.real (D.sourceBall i 0 1) := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    rw [h₁] at hi
    exact ⟨(mul_le_mul_of_nonneg_left hi.1 (inv_pos.mpr hμ).le).trans_eq (inv_mul_cancel₀ hμ.ne'),
      (inv_mul_cancel₀ hμ.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left hi.2 (inv_pos.mpr hμ).le)⟩
  have hcut (s : ℝ) (hs' : s ≤ 2) : Tendsto (fun m => ∫ z, χ s m z) atTop (𝓝 v) := by
    simpa only [setIntegral_const, smul_eq_mul, mul_one, χ, v] using
      cutoff_integral (0 : EuclideanSpace ℝ (Fin k)) zero_lt_one hs' (G := fun _ => (1 : ℝ)) continuous_const
  have hpos (F : EuclideanSpace ℝ (Fin k) → ℝ) (hF : Continuous F) (hn : ∀ z, 0 ≤ F z)
      (ht : tsupport F ⊆ ball 0 L) :
      Tendsto (A L F) atTop (𝓝 (v⁻¹ * ∫ z, F z)) := by
    have htend (s : ℝ) (hs' : s ≤ 2) (m : ℕ) :
        Tendsto (fun i => A L F i * (∫ z, χ s m z) - A R (χ s m) i * (∫ z, F z))
          atTop (𝓝 0) := by
      have hχ : tsupport (χ s m) ⊆ ball 0 R := cutoff_support 0 1 s m hs' (fun _ => 1)
      have hlim := hprop (max L R) (hL.trans_le (le_max_left ..)) F (χ s m) hF
        (by unfold χ cutoff; fun_prop) hn (fun z => mul_nonneg (cutoff_range ..).1 zero_le_one)
        (ht.trans (ball_subset_ball (le_max_left ..)))
        (hχ.trans (ball_subset_ball (le_max_right ..)))
      refine hlim.congr' ?_
      filter_upwards [D.source_integral_stable (μ := μ) hL (le_max_left L R) ht,
        D.source_integral_stable (μ := μ) hR (le_max_right L R) hχ] with i hi hj
      unfold A
      rw [hi, hj]
    exact tendsto_of_proportional_cutoffs (integral_nonneg hn) hv hsqueeze
      (hcut (-1) (by norm_num)) (hcut 2 le_rfl)
      (htend (-1) (by norm_num)) (htend 2 le_rfl)
  let U := fun z => max (G z) 0
  let V := fun z => max (-G z) 0
  have hu : Continuous U := hG.max continuous_const
  have hw : Continuous V := hG.neg.max continuous_const
  have he (z) : U z - V z = G z := by
    unfold U V
    rcases le_total (G z) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  have hsupp (H : EuclideanSpace ℝ (Fin k) → ℝ) (h : ∀ z, G z = 0 → H z = 0) : tsupport H ⊆ ball 0 L := by
    refine Set.Subset.trans (closure_minimal (fun z hz => ?_) (isClosed_tsupport G)) hs
    exact subset_closure (show z ∈ Function.support G from fun e => hz (h z e))
  have hU := hsupp U (by intro z hz; simp [U, hz])
  have hV := hsupp V (by intro z hz; simp [V, hz])
  have hlim := (hpos U hu (fun _ => le_max_right ..) hU).sub
    (hpos V hw (fun _ => le_max_right ..) hV)
  rw [← mul_sub, ← integral_sub (hu.integrable_of_hasCompactSupport (compact_of_supported hU))
    (hw.integrable_of_hasCompactSupport (compact_of_supported hV))] at hlim
  simp only [he] at hlim
  refine hlim.congr' ?_
  filter_upwards [D.coord_integrable hf 0 hL hu, D.coord_integrable hf 0 hL hw] with i hi hj
  unfold A
  rw [← mul_sub, ← integral_sub hi hj]
  simp only [he]

end KahlerRigidity.CheegerColding.BlowDown

