import CriticalMT.DiscSharp
import CriticalMT.SharpParameter
import CriticalMT.Nonzero
import CriticalMT.LogTest

/-!
# Failure of every larger coefficient, already for smooth potentials

The change of real and complex coordinates follows KE-ball's
CegrellRadialTests (Apache 2.0).
-/

set_option autoImplicit false
open Filter MeasureTheory Metric Set TopologicalSpace KEBall KEBall.BedfordTaylor
open KEBall.Cegrell KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
open scoped ENNReal ContDiff

namespace CriticalMT

variable {n : ℕ}

theorem smooth_obstruction (hn : 0 < n) {a : ℝ} (ha : (n:ℝ) < a) (M : ℝ) :
    ∃ q : ComplexModel n → ℝ, ∃ hq : IsE0 (complexUnitBall n) q,
      boundedEnergy hq ≤ 1 ∧ ENNReal.ofReal M < criticalIntegral a (fun x => (q x : EReal)) ∧
      ∃ W : Opens (ComplexModel n), closure (complexUnitBall n : Set (ComplexModel n)) ⊆ W ∧
        ContDiffOn ℝ ∞ q W ∧ EqOn q 0 (frontier (complexUnitBall n : Set (ComplexModel n))) := by
  by_cases h : n = 1
  · subst n
    exact smooth_disc_supercritical_unbounded (by simpa using ha) M
  have hn₂ : 2 ≤ n := by omega
  obtain ⟨t, ht, c, hc, hv, he, hlarge⟩ := smooth_supercritical_unbounded hn₂ ha M
  let u := testPotential n t
  let e := (complexCoordinates n).symm
  let q := fun x => c * u (e x)
  have hq : IsE0 (complexUnitBall n) q := (testPotential_isE0 hn₂ ht.1 ht.2).const_mul hc
  have hfun : (fun x => (c : EReal) * realModelPotential u x) =
      (fun x => (q x : EReal)) := by
    funext x
    simp only [q, realModelPotential, e, EReal.coe_mul]
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · rw [← energy_eq_boundedEnergy hn hq]
    have haux {f g : ComplexModel n → EReal} (hfg : f = g)
        (hf : IsE1 (complexUnitBall n) f) (hg : IsE1 (complexUnitBall n) g) :
        energy hf = energy hg := by subst g; rfl
    exact (haux hfun hv hq.isE1).symm.trans_le he
  · rw [← hfun]
    exact hlarge
  · obtain ⟨⟨U, hU, hCU, hSu⟩, _, hB⟩ := testPotential_admissible hn₂ ht.1 ht.2
    let W : Opens (ComplexModel n) := ⟨e ⁻¹' U, hU.preimage e.continuous⟩
    refine ⟨W, ?_, ?_, ?_⟩
    · have hcl : closure (complexUnitBall n : Set (ComplexModel n)) =
          closedBall (0 : ComplexModel n) 1 := closure_ball _ one_ne_zero
      rw [hcl]
      intro z hz
      apply hCU
      change dist (e z) 0 ≤ 1
      rw [dist_zero_right, e.norm_map]
      exact mem_closedBall_zero_iff.mp hz
    · exact contDiffOn_const.mul
        (hSu.comp e.toContinuousLinearEquiv.contDiff.contDiffOn (fun _ hx => hx))
    · intro z hz
      change c * testPotential n t (e z) = 0
      refine mul_eq_zero_of_right _ ?_
      apply hB
      change dist (e z) 0 = 1
      rw [dist_zero_right, e.norm_map]
      change z ∈ frontier (ball (0 : ComplexModel n) 1) at hz
      rw [frontier_ball _ one_ne_zero] at hz
      exact mem_sphere_zero_iff_norm.mp hz

/-- For each coefficient strictly above αₙ and every proposed bound M,
there is a nonzero smooth PSH counterexample with zero boundary values.
The volume here is normalized by the volume of the unit ball. -/
theorem paper_sharp (hn : 0 < n) {A : ℝ} (ha : paperAlpha n < A) (M : ℝ) :
    ∃ u : ComplexModel n → ℝ, ∃ hu : IsE0 (complexUnitBall n) u,
      (∃ z ∈ complexUnitBall n, u z ≠ 0) ∧
      (∃ W : Opens (ComplexModel n), closure (complexUnitBall n : Set (ComplexModel n)) ⊆ W ∧
        ContDiffOn ℝ ∞ u W ∧ EqOn u 0 (frontier (complexUnitBall n : Set (ComplexModel n)))) ∧
      ENNReal.ofReal M < domainIntegral (complexUnitBall n) A
        (fun z => u z / paperNorm n (boundedEnergy hu)) := by
  obtain ⟨a, han, hcoef⟩ := sharp_parameter hn ha
  obtain ⟨u, hu, he, hlarge, hsm⟩ := smooth_obstruction hn han (max M 1)
  have hq : 0 < ((n:ℝ)+1)/n := by positivity
  have hne : ∃ z ∈ complexUnitBall n, u z ≠ 0 := by
    by_contra! hz
    have heq : criticalIntegral a (fun z => (u z : EReal)) = 1 := by
      calc
        _ = ∫⁻ _x in unitBall n, (1 : ℝ≥0∞) ∂volume0 n := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet :
              MeasurableSet (unitBall n))] with x hx
          simp [hz _ (ball_coordinates hx), ENNReal.zero_rpow_of_pos hq]
        _ = 1 := by simp [lintegral_const, volume0_unitBall n hn]
    rw [heq] at hlarge
    have hone : 1 ≤ ENNReal.ofReal (max M 1) := by simp
    exact (not_lt_of_ge hone) hlarge
  have hp := energy_pos_of_nonzero hn (R := 1) (by exact Set.Subset.rfl) hu hne
  refine ⟨u, hu, hne, hsm, (ENNReal.ofReal_le_ofReal (le_max_left M 1)).trans_lt
    (hlarge.trans_le ?_)⟩
  unfold criticalIntegral domainIntegral
  rw [preimage_complexUnitBall]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet :
      MeasurableSet (unitBall n))] with x hx
  have hneg := hu.nonpositive_unitBall hn _ (ball_coordinates hx)
  have hpos := neg_nonneg.mpr hneg
  have ht := Real.rpow_nonneg hpos (((n:ℝ)+1)/n)
  rw [← EReal.coe_neg, EReal.real_coe_toENNReal, ENNReal.ofReal_rpow_of_nonneg hpos hq.le,
    EReal.coe_ennreal_ofReal, max_eq_left (by exact_mod_cast ht),
    ← EReal.coe_mul, EReal.exp_coe, ← abs_of_nonpos hneg]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hcoef _ hp he _))

end CriticalMT
