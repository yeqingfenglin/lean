import CriticalMT.Mass
import CriticalMT.Dilation

/-!
# Exponential volume decay under a uniform bound for the total mass

This is the approximation form: the input is a decreasing sequence of
E₀ potentials with uniformly bounded Monge–Ampère masses. No weak limit
measure or choice of canonical approximating sequence occurs in the bound.
-/

set_option autoImplicit false
open Filter MeasureTheory Metric Set TopologicalSpace
open KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
open scoped ENNReal Topology

namespace CriticalMT

variable {n : ℕ} {Ω : Opens (ComplexModel n)} {R s M : ℝ}

private theorem sublevel_euclidean (hn : 0 < n) (hlog : 2 ≤ n → LogBound n)
    (hR : 0 < R) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    {v : ComplexModel n → ℝ} (hv : IsE0 Ω v) (hs : 0 < s) (hM : 0 < M)
    (hmass : topMeasure hv.locallyBoundedPsh univ ≤ ENNReal.ofReal (M / (2 * Real.pi)^n)) :
    volume {x ∈ Ω | v x < -s} ≤ volume (ball (0 : ComplexModel n) R) *
      ENNReal.ofReal (Real.exp (harmonicConstant n - 2 * Real.pi * n * s / M ^ (1 / (n:ℝ)))) := by
  let K := {x ∈ Ω | v x < -s}
  have hK : IsOpen K := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hi := hv.psh.upperSemicontinuousOn x hx.1 ((-s : ℝ) : EReal)
      (EReal.coe_lt_coe_iff.mpr hx.2)
    rw [Ω.isOpen.nhdsWithin_eq hx.1] at hi
    filter_upwards [Ω.isOpen.mem_nhds hx.1, hi] with y hy hy'
    exact ⟨hy, EReal.coe_lt_coe_iff.mp hy'⟩
  let T := (fun x : ComplexModel n => R • x) ⁻¹' K
  have hT : MeasurableSet T := hK.measurableSet.preimage (continuous_id.const_smul R).measurable
  have hTΩ : T ⊆ dilatedDomain Ω R := fun _ h => h.1
  have hTB := dilatedDomain_le_unitBall hR hΩ
  have hmt : topMeasure (isE0_dilate hR hv).locallyBoundedPsh univ ≤
      ENNReal.ofReal (M / (2 * Real.pi)^n) := by
    have h := map_topMeasure_dilate hR hv.locallyBoundedPsh
    have heq := congrArg (fun μ : Measure (ComplexModel n) => μ univ) h
    rw [Measure.map_apply (show Continuous (fun x : ComplexModel n => R • x) by fun_prop).measurable MeasurableSet.univ,
      preimage_univ] at heq
    exact heq.le.trans hmass
  have h := sublevel_volume_of_mass hn hlog hTB (isE0_dilate hR hv) hs (by positivity)
    hmt hT hTΩ ((ae_restrict_mem hT).mono (fun _ hx => hx.2.le))
  have hr : ((2 * Real.pi) ^ n : ℝ) ^ (1 / (n : ℝ)) = 2 * Real.pi := by
    rw [one_div, Real.pow_rpow_inv_natCast (by positivity) hn.ne']
  rw [Real.div_rpow hM.le (by positivity), hr, div_div_eq_mul_div,
    show (n:ℝ) * s * (2 * Real.pi) = 2 * Real.pi * n * s by ring] at h
  have hle := (ENNReal.le_ofReal_iff_toReal_le
    ((ballVolume_le_one hn (hTΩ.trans hTB)).trans_lt ENNReal.one_lt_top).ne
    (Real.exp_pos _).le).mpr h
  have hd : Module.finrank ℝ (ComplexModel n) = 2 * n :=
    (complexCoordinates n).toLinearEquiv.finrank_eq.symm.trans (finrank_E n)
  let : Nontrivial (ComplexModel n) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [hd]; omega)
  have heq : volume (ball (0 : ComplexModel n) R) * ballVolume T = volume K := by
    rw [ballVolume_eq hT, InnerProductSpace.volume_ball_of_dim_even hd, hd]
    unfold T
    rw [Measure.addHaar_preimage_smul volume hR.ne', hd, abs_of_nonneg (by positivity),
      ← ENNReal.ofReal_pow hR.le, ← mul_assoc, ← mul_assoc,
      mul_assoc (ENNReal.ofReal (R ^ (2*n))),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.pi ^ n / (n.factorial : ℝ)),
      show Real.pi ^ n / (n.factorial : ℝ) * ((n.factorial : ℝ) / Real.pi ^ n) = 1 by field_simp,
      ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  exact heq.ge.trans (mul_le_mul_of_nonneg_left hle bot_le)

/-- The approximation definition of a mass bound in the manuscript normalization. -/
structure MassApproximation (Ω : Opens (ComplexModel n)) (u : ComplexModel n → EReal)
    (M : ℝ) where
  term : ℕ → ComplexModel n → ℝ
  mem : ∀ j, IsE0 Ω (term j)
  antitone : ∀ x ∈ Ω, Antitone (fun j => term j x)
  pointwise : ∀ x ∈ Ω, Tendsto (fun j => (term j x : EReal)) atTop (𝓝 (u x))
  mass : ∀ j, topMeasure (mem j).locallyBoundedPsh univ ≤ ENNReal.ofReal (M / (2 * Real.pi)^n)

theorem finite_mass_of_log (hn : 0 < n) (hlog : 2 ≤ n → LogBound n)
    (hR : 0 < R) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    {u : ComplexModel n → EReal} (hM : 0 < M) (a : MassApproximation Ω u M) (hs : 0 < s) :
    volume {x ∈ Ω | u x < ((-s : ℝ) : EReal)} ≤ volume (ball (0 : ComplexModel n) R) *
      ENNReal.ofReal (Real.exp (harmonicConstant n - 2 * Real.pi * n * s / M ^ (1 / (n:ℝ)))) := by
  let A (j : ℕ) := {x ∈ Ω | a.term j x < -s}
  have hmono : Monotone A := fun i j hij x hx =>
    ⟨hx.1, (a.antitone x hx.1 hij).trans_lt hx.2⟩
  have hsub : {x ∈ Ω | u x < ((-s : ℝ) : EReal)} ⊆ ⋃ j, A j := by
    intro x hx
    obtain ⟨j, hj⟩ := ((a.pointwise x hx.1).eventually_lt_const hx.2).exists
    exact mem_iUnion.mpr ⟨j, hx.1, EReal.coe_lt_coe_iff.mp hj⟩
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  exact iSup_le fun j => sublevel_euclidean hn hlog hR hΩ (a.mem j) hs hM (a.mass j)

end CriticalMT
