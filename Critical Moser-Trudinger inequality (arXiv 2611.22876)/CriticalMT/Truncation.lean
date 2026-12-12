import CriticalMT.TruncationContact
import KEBall.CegrellOrder
import KEBall.CegrellScaling
import KEBall.BedfordTaylorContact
import KEBall.BedfordTaylorObstacleEnvelope
import KEBall.SecondOrderMeanValue

/-!
# The double obstacle for the critical Moser–Trudinger inequality

For s ≥ 0, take the largest plurisubharmonic minorant v of min(u, 2u + s).
Only the contact set with the second branch contributes to the integral
of u − v against the Monge–Ampère measure of v. Contact domination on that
branch and homogeneity give exactly the factor 2ⁿ.
-/

set_option autoImplicit false

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Topology

namespace CriticalMT

open KEBall KEBall.BedfordTaylor KEBall.Cegrell
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocallyBoundedPshOn)

variable {n : ℕ} {u v : ComplexModel n → ℝ}

theorem upperSupports_of_smooth (hu : ContDiff ℝ 2 u) :
    UpperSupports (complexUnitBall n) u := by
  obtain ⟨C, L, hC, hL, hbound⟩ := exists_uniform_linearization_bounds (f := u)
    (isCompact_closedBall (0 : ComplexModel n) 1) (convex_closedBall _ _)
    (fun _ _ => hu.contDiffAt)
  refine ⟨C, L, hC, hL, fun x hx => ⟨fderiv ℝ u x,
    (hbound x (ball_subset_closedBall hx)).1, fun y hy => ?_⟩⟩
  have h := (hbound x (ball_subset_closedBall hx)).2 y (ball_subset_closedBall hy)
  rw [Real.norm_eq_abs] at h
  linarith only [(le_abs_self _).trans h]

/-- At a tie either of the two upper supports works. -/
theorem UpperSupports.min {Ω : Opens (ComplexModel n)}
    (hu : UpperSupports Ω u) (hv : UpperSupports Ω v) :
    UpperSupports Ω (fun x => min (u x) (v x)) := by
  obtain ⟨C, L, hC, hL, hu⟩ := hu
  obtain ⟨D, M, _, _, hv⟩ := hv
  refine ⟨max C D, max L M, hC.trans (le_max_left _ _), hL.trans (le_max_left _ _), ?_⟩
  intro x hx
  rcases le_total (u x) (v x) with h | h
  · obtain ⟨p, hp, hp'⟩ := hu x hx
    refine ⟨p, hp.trans (le_max_left _ _), fun y hy => ?_⟩
    dsimp only
    rw [min_eq_left h]
    exact (min_le_left _ _).trans ((hp' y hy).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))))
  · obtain ⟨p, hp, hp'⟩ := hv x hx
    refine ⟨p, hp.trans (le_max_right _ _), fun y hy => ?_⟩
    dsimp only
    rw [min_eq_right h]
    exact (min_le_right _ _).trans ((hp' y hy).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))))

theorem double_obstacle_integral {Ω : Opens (ComplexModel n)}
    (hu : IsLocallyBoundedPshOn Ω u) (hv : IsLocallyBoundedPshOn Ω v)
    {s : ℝ} (hle : ∀ x ∈ Ω, v x ≤ min (u x) (2 * u x + s))
    (hoff : topMeasure hv {x ∈ Ω | v x < min (u x) (2 * u x + s)} = 0) :
    (∫⁻ x, ENNReal.ofReal (u x - v x) ∂topMeasure hv) ≤
      ENNReal.ofReal ((2 : ℝ) ^ n) * (∫⁻ x, ENNReal.ofReal (-u x - s) ∂topMeasure hu) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  let hg := locallyBoundedPsh_add_const (locallyBoundedPsh_const_mul hu h2) s
  let D := {x ∈ Ω | v x = 2 * u x + s}
  have hvle (x) (hx : x ∈ Ω) : v x ≤ 2 * u x + s :=
    (hle x hx).trans (min_le_right _ _)
  have hdom : (topMeasure hv).restrict D ≤ topMeasure hg :=
    (topMeasure_restrict_contact_le hv hg hvle).trans Measure.restrict_le_self
  have hD : MeasurableSet D := by
    have he : D = (Ω : Set (ComplexModel n)) \ {x ∈ Ω | v x < 2 * u x + s} := by
      ext x
      exact ⟨fun hx => ⟨hx.1, fun h => h.2.ne hx.2⟩,
        fun hx => ⟨hx.1, (hvle x hx.1).antisymm (le_of_not_gt fun h => hx.2 ⟨hx.1, h⟩)⟩⟩
    rw [he]
    exact Ω.isOpen.measurableSet.diff (measurableSet_lt_of_locallyBoundedPsh hv hg)
  have hae : ∀ᵐ x ∂topMeasure hv, x ∈ Ω := ae_iff.mpr (topMeasure_compl hv)
  have haec : ∀ᵐ x ∂topMeasure hv, ¬ x ∈ {x ∈ Ω | v x < min (u x) (2 * u x + s)} := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hoff
  have heq : (fun x => ENNReal.ofReal (u x - v x)) =ᵐ[topMeasure hv]
      D.indicator (fun x => ENNReal.ofReal (-u x - s)) := by
    filter_upwards [hae, haec] with x hx hc
    have hvx := (hle x hx).antisymm (le_of_not_gt fun h => hc ⟨hx, h⟩)
    by_cases hd : x ∈ D
    · rw [indicator_of_mem hd, hd.2]
      congr 1
      ring
    · rw [indicator_of_notMem hd]
      have hu' : u x ≤ 2 * u x + s := le_of_not_gt fun h =>
        hd ⟨hx, hvx.trans (min_eq_right h.le)⟩
      rw [hvx, min_eq_left hu', sub_self, ENNReal.ofReal_zero]
  rw [lintegral_congr_ae heq, lintegral_indicator hD]
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (-u x - s) ∂topMeasure hg := lintegral_mono' hdom le_rfl
    _ = _ := by
      rw [topMeasure_add_const (locallyBoundedPsh_const_mul hu h2) s,
        topMeasure_const_mul hu h2, lintegral_smul_measure, smul_eq_mul]

set_option maxHeartbeats 600000 in
/-- A continuous bounded PSH competitor for the two-level energy test. -/
theorem exists_double_obstacle (hn : 0 < n) (hu : IsE0 (complexUnitBall n) u)
    (hsm : ContDiff ℝ 2 u) {s : ℝ} (hs : 0 ≤ s) :
    ∃ v : ComplexModel n → ℝ, ∃ hv : IsE0 (complexUnitBall n) v,
      ContinuousOn v (complexUnitBall n) ∧
      (∀ x ∈ complexUnitBall n, v x ≤ u x) ∧
      (∀ x ∈ complexUnitBall n, v x ≤ 2 * u x + s) ∧
      (∫⁻ x, ENNReal.ofReal (u x - v x) ∂topMeasure hv.locallyBoundedPsh) ≤
        ENNReal.ofReal ((2 : ℝ) ^ n) *
          (∫⁻ x, ENNReal.ofReal (-u x - s) ∂topMeasure hu.locallyBoundedPsh) := by
  let B := complexUnitBall n
  let g := fun x => 2 * u x + s
  let f := fun x => min (u x) (g x)
  have hg : ContDiff ℝ 2 g := (contDiff_const.mul hsm).add contDiff_const
  have hfc : Continuous f := hsm.continuous.min hg.continuous
  have hsup : UpperSupports B f :=
    (upperSupports_of_smooth hsm).min (upperSupports_of_smooth hg)
  have hu0 := hu.nonpositive_unitBall hn
  have hu2 := hu.const_mul (show (0 : ℝ) < 2 by norm_num)
  have h2f (x) (hx : x ∈ B) : 2 * u x ≤ f x :=
    le_min (by linarith [hu0 x hx]) (le_add_of_nonneg_right hs)
  have hf0 (x) (hx : x ∈ B) : f x ≤ 0 := (min_le_left _ _).trans (hu0 x hx)
  obtain ⟨M, hM⟩ := hu2.bounded
  have hf : UpperSemicontinuousOn (fun x => (f x : EReal)) B :=
    (continuous_coe_real_ereal.comp hfc).continuousOn.upperSemicontinuousOn
  have hl (x) (hx : x ∈ B) : ((-M : ℝ) : EReal) ≤ (f x : EReal) :=
    EReal.coe_le_coe_iff.mpr ((abs_le.mp (hM x hx)).1.trans (h2f x hx))
  have hr (x) (hx : x ∈ B) : (f x : EReal) ≤ 0 := EReal.coe_le_coe_iff.mpr (hf0 x hx)
  have hvol : (volume : Measure (ComplexModel n)) B < ⊤ :=
    (measure_mono subset_closure).trans_lt (isCompact_closure_complexUnitBall n).measure_lt_top
  obtain ⟨v, hv, hvb, hgreat⟩ := exists_bounded_psh_envelope hf hl hr hvol
  have hvf (x) (hx : x ∈ B) : v x ≤ f x := EReal.coe_le_coe_iff.mp (hvb x hx).2
  have hgreatest (w : ComplexModel n → ℝ) (hw : IsLocallyBoundedPshOn B w)
      (hwf : ∀ x ∈ B, w x ≤ f x) : ∀ x ∈ B, w x ≤ v x :=
    hgreat w hw (fun x hx => EReal.coe_le_coe_iff.mpr (hwf x hx))
  have hvE0 := hu2.of_ge hn hv (fun x hx => (hvf x hx).trans (hf0 x hx))
    (hgreatest _ hu2.locallyBoundedPsh h2f)
  have hc := topMeasure_off_contact_eq_zero hn hsup hv hvf hgreatest hfc
  exact ⟨v, hvE0, continuousOn_supportedEnvelope hsup hv hvf hgreatest,
    fun x hx => (hvf x hx).trans (min_le_left _ _),
    fun x hx => (hvf x hx).trans (min_le_right _ _),
    double_obstacle_integral hu.locallyBoundedPsh hv hvf hc⟩

end CriticalMT
