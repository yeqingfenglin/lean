import CriticalMT.Truncation
import KEBall.BedfordTaylorUniformLimit
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.Algebra.Indicator

/-!
# The envelope of a continuous obstacle

Approximate from below with a prescribed uniform error. Order preservation
and translation covariance give the same uniform error on the envelopes.
A compactly supported test strictly off contact then vanishes against the
approximating measures for all sufficiently large indices.
-/

set_option autoImplicit false

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Topology

namespace CriticalMT

open KEBall KEBall.BedfordTaylor KEBall.Cegrell
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocallyBoundedPshOn)

variable {n : ℕ} {f v : ComplexModel n → ℝ}

/-- The zero extension of a continuous bounded Cegrell potential is continuous,
even if the original function is given arbitrary values on the frontier. -/
theorem continuous_zeroExtension {Ω : Opens (ComplexModel n)} (hu : IsE0 Ω v)
    (hc : ContinuousOn v Ω) : Continuous ((Ω : Set (ComplexModel n)).indicator v) := by
  classical
  have hz (x) (hx : x ∈ frontier (Ω : Set (ComplexModel n))) :
      x ∉ (Ω : Set (ComplexModel n)) := by
    rw [frontier, Ω.isOpen.interior_eq] at hx
    exact hx.2
  apply continuous_if' (p := fun x => x ∈ (Ω : Set (ComplexModel n)))
    (f := v) (g := fun _ => 0) _ _ hc continuousOn_const
  · intro x hx
    rw [if_neg (hz x hx)]
    exact hu.boundary x hx
  · intro x hx
    rw [if_neg (hz x hx)]
    exact tendsto_const_nhds

theorem exists_envelope (hf : Continuous f)
    (hf0 : ∀ x ∈ complexUnitBall n, f x ≤ 0) :
    ∃ v : ComplexModel n → ℝ, IsLocallyBoundedPshOn (complexUnitBall n) v ∧
      (∀ x ∈ complexUnitBall n, v x ≤ f x) ∧
      (∀ w : ComplexModel n → ℝ, IsLocallyBoundedPshOn (complexUnitBall n) w →
        (∀ x ∈ complexUnitBall n, w x ≤ f x) → ∀ x ∈ complexUnitBall n, w x ≤ v x) := by
  let B := complexUnitBall n
  have hK := isCompact_closure_complexUnitBall n
  have hvol : (volume : Measure (ComplexModel n)) B < ⊤ :=
    (measure_mono subset_closure).trans_lt hK.measure_lt_top
  obtain ⟨x, _, hx⟩ := hK.exists_isMinOn
    ⟨0, subset_closure (show (0 : ComplexModel n) ∈ B from mem_ball_self zero_lt_one)⟩
    hf.continuousOn
  have husc : UpperSemicontinuousOn (fun y => (f y : EReal)) B :=
    (continuous_coe_real_ereal.comp hf).continuousOn.upperSemicontinuousOn
  obtain ⟨v, hv, hvb, hgreat⟩ := exists_bounded_psh_envelope (m := f x) husc
    (fun y hy => EReal.coe_le_coe_iff.mpr (hx (subset_closure hy)))
    (fun y hy => EReal.coe_le_coe_iff.mpr (hf0 y hy)) hvol
  exact ⟨v, hv, fun y hy => EReal.coe_le_coe_iff.mp (hvb y hy).2,
    fun w hw hwf => hgreat w hw (fun y hy => EReal.coe_le_coe_iff.mpr (hwf y hy))⟩

private theorem envelope_approx_one (hn : 0 < n) (hf : Continuous f)
    (hf0 : ∀ x ∈ complexUnitBall n, f x ≤ 0)
    (hv : IsLocallyBoundedPshOn (complexUnitBall n) v)
    (hvf : ∀ x ∈ complexUnitBall n, v x ≤ f x)
    (hgreat : ∀ w : ComplexModel n → ℝ, IsLocallyBoundedPshOn (complexUnitBall n) w →
      (∀ x ∈ complexUnitBall n, w x ≤ f x) → ∀ x ∈ complexUnitBall n, w x ≤ v x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ComplexModel n → ℝ, ∃ hq : IsLocallyBoundedPshOn (complexUnitBall n) q,
      ContinuousOn q (complexUnitBall n) ∧ (∀ x ∈ complexUnitBall n, dist (v x) (q x) ≤ ε) ∧
      topMeasure hq {x ∈ complexUnitBall n | v x + ε < f x} = 0 := by
  obtain ⟨g, hg, herr, _⟩ := hf.exists_contDiff_approx 2
    (ε := fun _ => ε / 2) continuous_const (fun _ => half_pos hε)
  let p := fun x => g x - ε / 2
  have hp : ContDiff ℝ 2 p := hg.sub contDiff_const
  have hbound (x) : f x - ε ≤ p x ∧ p x ≤ f x := by
    have h := herr x
    rw [Real.dist_eq, abs_lt] at h
    dsimp only [p]
    constructor <;> linarith
  obtain ⟨q, hq, hqp, hmax⟩ := exists_envelope hp.continuous
    (fun x hx => (hbound x).2.trans (hf0 x hx))
  have hqv := hgreat q hq (fun x hx => (hqp x hx).trans (hbound x).2)
  have hvq := hmax _ (locallyBoundedPsh_add_const hv (-ε)) (fun x hx => by
    rw [← sub_eq_add_neg]
    exact (sub_le_sub (hvf x hx) le_rfl).trans (hbound x).1)
  have hsup := upperSupports_of_smooth hp
  have hoff := topMeasure_off_contact_eq_zero hn hsup hq hqp hmax hp.continuous
  refine ⟨q, hq, continuousOn_supportedEnvelope hsup hq hqp hmax, ?_, ?_⟩
  · intro x hx
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hqv x hx))]
    linarith only [hvq x hx]
  · apply measure_mono_null _ hoff
    intro x hx
    exact ⟨hx.1, by linarith only [hqv x hx.1, hx.2, (hbound x).1]⟩

set_option maxHeartbeats 600000 in
/-- Contact support for an arbitrary continuous nonpositive obstacle. -/
theorem continuous_envelope_contact (hn : 0 < n) (hf : Continuous f)
    (hf0 : ∀ x ∈ complexUnitBall n, f x ≤ 0)
    (hv : IsLocallyBoundedPshOn (complexUnitBall n) v)
    (hvf : ∀ x ∈ complexUnitBall n, v x ≤ f x)
    (hgreat : ∀ w : ComplexModel n → ℝ, IsLocallyBoundedPshOn (complexUnitBall n) w →
      (∀ x ∈ complexUnitBall n, w x ≤ f x) → ∀ x ∈ complexUnitBall n, w x ≤ v x) :
    ContinuousOn v (complexUnitBall n) ∧ topMeasure hv {x ∈ complexUnitBall n | v x < f x} = 0 := by
  let B := complexUnitBall n
  let ε (j : ℕ) := 1 / ((j : ℝ) + 1)
  have hε (j) : 0 < ε j := by dsimp [ε]; positivity
  have hlim : Tendsto ε atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ)
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop 1
  choose q hq hqc hdist hoff using fun j => envelope_approx_one hn hf hf0 hv hvf hgreat (hε j)
  have hU : TendstoUniformlyOn q v atTop B := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro δ hδ
    exact (hlim.eventually_lt_const hδ).mono fun j hj x hx => (hdist j x hx).trans_lt hj
  have hvc := hU.continuousOn (Eventually.of_forall hqc).frequently
  refine ⟨hvc, ?_⟩
  let S := {x ∈ B | v x < f x}
  have hS : IsOpen S := isOpen_iff_mem_nhds.mpr (by
    intro x hx
    have hmem : ∀ᶠ y in 𝓝 x, y ∈ B := B.isOpen.mem_nhds hx.1
    have hvx := (hvc x hx.1).continuousAt (B.isOpen.mem_nhds hx.1)
    have hlt := hvx.tendsto.eventually_lt hf.continuousAt.tendsto hx.2
    filter_upwards [hmem, hlt] with y hy hy'
    exact ⟨hy, hy'⟩)
  let W : Opens (ComplexModel n) := ⟨S, hS⟩
  have hWB : W ≤ B := fun _ hx => hx.1
  have hzero : (topMeasure hv).restrict (W : Set (ComplexModel n)) ≤ 0 := by
    apply ambientMeasure_le_of_smooth_test (U := W)
    · rw [Measure.restrict_apply W.isOpen.measurableSet.compl, compl_inter_self, measure_empty]
    · simp
    · intro K hK hKW
      exact (Measure.restrict_le_self _).trans_lt
        (topMeasure_finite_on_compact hv hK (hKW.trans hWB))
    · simp
    intro φ _
    have hφB := φ.tsupport_subset.trans hWB
    have hφc : IsCompact (tsupport φ) := φ.hasCompactSupport
    obtain ⟨δ, hδ, hgap⟩ := hφc.exists_forall_le' (f := fun x => f x - v x)
      (hf.continuousOn.sub (hvc.mono hφB))
      (a := 0) (fun x hx => sub_pos.mpr (φ.tsupport_subset hx).2)
    have hφ0 : ∀ x ∉ W, φ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hφ0, integral_zero_measure]
    apply le_of_tendsto (tendsto_topMeasure_of_tendstoUniformlyOn hq hU
      φ φ.continuous φ.hasCompactSupport hφB)
    filter_upwards [hlim.eventually_lt_const hδ] with j hj
    have hnul : topMeasure (hq j) (tsupport φ) = 0 := by
      apply measure_mono_null _ (hoff j)
      intro x hx
      exact ⟨hφB hx, by linarith only [hj, hgap x hx]⟩
    have hs : ∀ x ∉ tsupport φ, φ x = 0 := fun _ hx => image_eq_zero_of_notMem_tsupport hx
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs,
      Measure.restrict_zero_set hnul, integral_zero_measure]
  exact Measure.restrict_eq_zero.mp (le_antisymm hzero bot_le)

set_option maxHeartbeats 500000 in
/-- The double obstacle for continuous bounded Cegrell potentials. -/
theorem exists_double_obstacle_of_continuousOn (hn : 0 < n)
    (hu : IsE0 (complexUnitBall n) v) (hc : ContinuousOn v (complexUnitBall n))
    {s : ℝ} (hs : 0 ≤ s) :
    ∃ w : ComplexModel n → ℝ, ∃ hw : IsE0 (complexUnitBall n) w,
      ContinuousOn w (complexUnitBall n) ∧
      (∀ x ∈ complexUnitBall n, w x ≤ v x) ∧
      (∀ x ∈ complexUnitBall n, w x ≤ 2 * v x + s) ∧
      (∫⁻ x, ENNReal.ofReal (v x - w x) ∂topMeasure hw.locallyBoundedPsh) ≤
        ENNReal.ofReal ((2 : ℝ) ^ n) *
          (∫⁻ x, ENNReal.ofReal (-v x - s) ∂topMeasure hu.locallyBoundedPsh) := by
  let B := complexUnitBall n
  let g := (B : Set (ComplexModel n)).indicator v
  let f := fun x => min (g x) (2 * g x + s)
  have hg : Continuous g := continuous_zeroExtension hu hc
  have hf : Continuous f := hg.min ((continuous_const.mul hg).add continuous_const)
  have he (x) (hx : x ∈ B) : f x = min (v x) (2 * v x + s) := by
    simp only [f, g, indicator_of_mem hx]
  have hu0 := hu.nonpositive_unitBall hn
  have hf0 (x) (hx : x ∈ B) : f x ≤ 0 := by
    rw [he x hx]
    exact (min_le_left _ _).trans (hu0 x hx)
  obtain ⟨w, hw, hwf, hgreat⟩ := exists_envelope hf hf0
  obtain ⟨hwc, hoff⟩ := continuous_envelope_contact hn hf hf0 hw hwf hgreat
  have hu2 := hu.const_mul (show (0 : ℝ) < 2 by norm_num)
  have h2f (x) (hx : x ∈ B) : 2 * v x ≤ f x := by
    rw [he x hx]
    exact le_min (by linarith [hu0 x hx]) (le_add_of_nonneg_right hs)
  have hwE0 := hu2.of_ge hn hw (fun x hx => (hwf x hx).trans (hf0 x hx))
    (hgreat _ hu2.locallyBoundedPsh h2f)
  have hle (x) (hx : x ∈ B) := (hwf x hx).trans_eq (he x hx)
  refine ⟨w, hwE0, hwc, fun x hx => (hle x hx).trans (min_le_left _ _),
    fun x hx => (hle x hx).trans (min_le_right _ _),
    double_obstacle_integral hu.locallyBoundedPsh hw hle ?_⟩
  apply measure_mono_null _ hoff
  intro x hx
  exact ⟨hx.1, hx.2.trans_eq (he x hx.1).symm⟩

end CriticalMT
