import KahlerRigidity.CheegerColding.MeasureContraction
import KahlerRigidity.CheegerColding.ContractionPoint
import KahlerRigidity.CheegerColding.TranslationIntegral
import KahlerRigidity.CheegerColding.NormalizeVolume

/-!
# Asymptotic translation invariance from a source transport estimate

An MCP transport with pole at the sample of t/s moves points by nearly t
in the Euclidean coordinates. Its cost tends to one as s tends to zero.
The limit in the blow-down sequence is taken with s fixed.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding.BlowDown

open Filter MeasureTheory Metric
open scoped Topology ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {n k : ℕ}
variable (D : BlowDown X (0 : EuclideanSpace ℝ (Fin k)))

private theorem translate_bound (h : MeasureContraction μ n)
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤)
    {L : ℝ} (hL : 0 < L) (f : EuclideanSpace ℝ (Fin k) → ℝ) (t : EuclideanSpace ℝ (Fin k))
    (hc : Continuous f) (hp : ∀ z, 0 ≤ f z) (hs : tsupport f ⊆ ball 0 L)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop,
      (∫ y in D.sourceBall i 0 L, f (D.coordinates i y + t) ∂μ) -
        (∫ y in D.sourceBall i 0 L, f (D.coordinates i y) ∂μ) ≤
      μ.real (D.sourceBall i 0 L) * ε := by
  have hk : HasCompactSupport f :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) L).of_isClosed_subset (isClosed_tsupport _)
      (hs.trans ball_subset_closedBall)
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuous hc
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (hk.uniformContinuous_of_continuous hc) (ε/2) (half_pos hε)
  have ht : Tendsto (fun s : ℝ => (1-(1-s)^(2*n))*M) (𝓝[>] 0) (𝓝 0) := by
    have ht' : Continuous (fun s : ℝ => (1-(1-s)^(2*n))*M) := by fun_prop
    simpa using (ht'.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  obtain ⟨s,hs₁,hs₂,hsmall,hb,hclose⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)).and
    ((ht.eventually (gt_mem_nhds (half_pos hε))).and ((D.contraction_bounded L hL t).and
    (D.contraction_close L hL t δ hδ))))).exists
  change 0 < s at hs₁
  let q := (1-s)^(2*n)
  have hq : 0 < q := pow_pos (sub_pos.mpr hs₂) _
  have hq' : q ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hs₂.le) (sub_le_self _ hs₁.le)
  have hcost (z : EuclideanSpace ℝ (Fin k)) : (1-q)*f z < ε/2 :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM z)) (sub_nonneg.mpr hq')).trans_lt hsmall
  let R := 2*L + ‖t‖ + 2
  have hLR : L ≤ R := by unfold R; linarith [norm_nonneg t]
  filter_upwards [hb,hclose,D.source_integral_stable (μ := μ) hL hLR hs,
    D.coord_integrable hf 0 (hL.trans_le hLR) hc,
    D.coord_integrable hf 0 hL (show Continuous (fun z => f (z+t)) by fun_prop)] with i hi hj hw hi₁ hi₂
  let U := D.sourceBall i 0 L
  have hV : MeasurableSet (D.sourceBall i 0 R) := measurableSet_ball
  have hconst : IntegrableOn (fun _ => ε) U μ := integrableOn_const (hf _ _ (mul_pos (D.pos _) hL))
  have hh := h.integral_le (D.sample i 0) (D.sample i (s⁻¹ • t))
    (mul_pos (D.pos i) hL) hs₁ hs₂
    (((show Integrable (fun y => f (D.coordinates i y + t)) (μ.restrict U)
      from hi₂).sub hconst).const_mul q⁻¹)
    (hi₁.integrable_indicator hV) (Set.indicator_nonneg fun _ _ => hp _) (by
      intro y hy w h₁ h₂
      rw [Set.indicator_of_mem (hi y hy w h₁),inv_mul_le_iff₀ hq]
      have he := (abs_lt.mp (show |f (D.coordinates i w) - f (D.coordinates i y + t)| < ε/2 from
        by rw [← Real.dist_eq]; exact hu (hj y hy w h₁ h₂))).1
      change f (D.coordinates i y + t) - ε ≤ _
      linarith only [he,hcost (D.coordinates i w)])
  change q * (∫ y in U, q⁻¹ * (f (D.coordinates i y + t) - ε) ∂μ) ≤ _ at hh
  rw [integral_const_mul,mul_inv_cancel_left₀ hq.ne',integral_sub hi₂ hconst,
    setIntegral_const,smul_eq_mul,integral_indicator hV,hw] at hh
  exact sub_le_comm.mp hh

private theorem volume_bound (h : MeasureContraction μ n)
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤)
    (hp : ∀ x r, 0 < r → 0 < μ (ball x r))
    {L : ℝ} (i : ℕ) :
    (μ.real (D.sourceBall i 0 1))⁻¹ * μ.real (D.sourceBall i 0 L) ≤ (max 1 L)^(2*n) := by
  let b := max 1 L
  have hb : 0 < b := lt_max_of_lt_left zero_lt_one
  have hr := D.pos i
  have hr' := mul_pos hr hb
  have hg := h.bishopGromov hf (D.sample i 0) hr hr'
    (le_mul_of_one_le_right hr.le (le_max_left _ _))
  have hm : μ.real (D.sourceBall i 0 L) ≤ μ.real (D.sourceBall i 0 b) :=
    measureReal_mono (ball_subset_ball
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le)) (hf _ _ hr')
  have hu : 0 < μ.real (ball (D.sample i 0) (D.scale i)) :=
    ENNReal.toReal_pos (hp _ _ hr).ne' (hf _ _ hr)
  rw [show D.sourceBall i 0 1 = ball (D.sample i 0) (D.scale i * 1) from rfl, mul_one, inv_mul_le_iff₀ hu]
  refine hm.trans ?_
  unfold volumeRatio at hg
  rw [mul_pow,div_le_div_iff₀ (by positivity) (by positivity),← mul_assoc,
    mul_right_comm _ _ (b^(2*n))] at hg
  exact (mul_le_mul_iff_left₀ (pow_pos hr (2*n))).mp hg

/-- On a Euclidean blow-down the normalized source volumes converge
locally weakly to normalized Lebesgue measure. -/
theorem weakVolume_of_contraction (h : MeasureContraction μ n)
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤)
    (hp : ∀ x r, 0 < r → 0 < μ (ball x r)) :
    D.WeakVolume μ D.coordinates := by
  apply D.weakVolume_of_proportional hf hp
  intro L hL F G hF hG pF pG sF sG
  let C := (max 1 L)^(2*n)
  have hC : 0 < C := pow_pos (lt_max_of_lt_left zero_lt_one) _
  let u := fun i => (μ.real (D.sourceBall i 0 1))⁻¹
  let ν := fun i => ENNReal.ofReal (u i) • μ.restrict (D.sourceBall i 0 L)
  have hu (i) : 0 ≤ u i := by unfold u; positivity
  have hfin (i) : ν i Set.univ ≠ ⊤ := by
    simp only [ν,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf _ _ (mul_pos (D.pos _) hL))
  have hb (i) : (ν i).real Set.univ ≤ C := by
    unfold ν
    rw [measureReal_def,Measure.smul_apply,smul_eq_mul,
      Measure.restrict_apply_univ,ENNReal.toReal_mul, ENNReal.toReal_ofReal (hu i)]
    exact D.volume_bound (L := L) h hf hp i
  have forward (f : EuclideanSpace ℝ (Fin k) → ℝ) (t : EuclideanSpace ℝ (Fin k)) (hc : Continuous f) (hn : ∀ z, 0 ≤ f z)
      (hs : tsupport f ⊆ ball 0 L) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in atTop, (∫ y, f (D.coordinates i y + t) ∂ν i) -
        (∫ y, f (D.coordinates i y) ∂ν i) ≤ ε := by
    filter_upwards [D.translate_bound h hf hL f t hc hn hs (ε/C) (div_pos hε hC)] with i hi
    simp only [ν,integral_smul_measure,ENNReal.toReal_ofReal (hu i),smul_eq_mul,← mul_sub]
    refine (mul_le_mul_of_nonneg_left hi (hu i)).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (D.volume_bound (L := L) h hf hp i)
      (div_pos hε hC).le).trans_eq (mul_div_cancel₀ ε hC.ne')
  have ht (f : EuclideanSpace ℝ (Fin k) → ℝ) (t : EuclideanSpace ℝ (Fin k)) (hc : Continuous f) (hn : ∀ z, 0 ≤ f z)
      (hs : tsupport f ⊆ ball 0 L) (hs' : tsupport (fun z => f (z+t)) ⊆ ball 0 L) :
      Tendsto (fun i => (∫ y, f (D.coordinates i y + t) ∂ν i) -
        ∫ y, f (D.coordinates i y) ∂ν i) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [forward f t hc hn hs _ (half_pos hε),
      forward (fun z => f (z+t)) (-t) (by fun_prop) (fun z => hn _) hs' _ (half_pos hε)]
      with i h₁ h₂
    simp only [add_assoc, neg_add_cancel, add_zero] at h₂
    rw [Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith
  have hh := integral_proportional ν D.coordinates D.coordinates_measurable C L hL hfin hb ht
    F G hF hG pF pG sF sG
  simpa only [ν,integral_smul_measure,ENNReal.toReal_ofReal (hu _),smul_eq_mul,u] using hh

end KahlerRigidity.CheegerColding.BlowDown
