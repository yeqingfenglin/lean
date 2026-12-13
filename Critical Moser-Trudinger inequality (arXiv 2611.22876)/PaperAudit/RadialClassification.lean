import RadialODE
import RadialProfile
import CriticalMT.MeanField

/-! # Classification of radial mean field solutions on the unit disc

The first integrals determine the Euler derivative. The final ray
integration and the mass normalization then identify the solution.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open KEBall CriticalMT CriticalMT.MeanField Metric Set Filter MeasureTheory
open scoped ContDiff Topology

namespace PaperAudit

variable {Λ μ : ℝ} {u : E 1 → ℝ}

theorem disc_radial_parameter (hu : IsSolution 1 μ u)
    (hr : ∀ x ∈ closedUnitBall 1, ∀ y ∈ closedUnitBall 1, ‖x‖ = ‖y‖ → u x = u y) :
    ∃ b : ℝ, 0 < b ∧ EqOn u (radialPotential 1 b) (closedUnitBall 1) ∧
      μ = radialCoefficient 1 b := by
  obtain ⟨z,hz⟩ := NormedSpace.sphere_nonempty (x := (0 : E 1)) (r := 1) |>.mpr zero_le_one
  have hzn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  let p : ℝ → E 1 := fun t => Real.sqrt t • z
  let v : ℝ → ℝ := fun t => u (p t)
  let q : ℝ → ℝ := fun t => boundarySlope u (p t)
  have hpn (t : ℝ) : ‖p t‖ = Real.sqrt t := by
    rw [show p t = Real.sqrt t • z from rfl, norm_smul, hzn, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  have hps (t : ℝ) (ht : 0 ≤ t) : ‖p t‖ ^ 2 = t := by
    rw [hpn, Real.sq_sqrt ht]
  have hpm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : p t ∈ closedUnitBall 1 := by
    rw [closedUnitBall, mem_closedBall, dist_zero_right]
    nlinarith [hps t ht.1, ht.2]
  have he (x : E 1) (hx : x ∈ closedUnitBall 1) : u x = v (‖x‖ ^ 2) := by
    have hn : ‖p (‖x‖ ^ 2)‖ = ‖x‖ := by rw [hpn, Real.sqrt_sq (norm_nonneg _)]
    apply hr x hx (p (‖x‖ ^ 2)) _ hn.symm
    simpa only [closedUnitBall, mem_closedBall, dist_zero_right, hn] using hx
  have hp : Continuous p := Real.continuous_sqrt.smul continuous_const
  have hv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ ∞ v t := by
    have hpd : ContDiffAt ℝ ∞ p t :=
      (Real.contDiffAt_sqrt ht.1.ne').smul contDiffAt_const
    exact (hu.2.1.contDiffAt (hpm t ⟨ht.1.le,ht.2.le⟩)).comp t hpd
  have hvC : ContinuousOn v (Icc 0 1) := by
    intro t ht
    exact ((hu.2.1.contDiffAt (hpm t ht)).continuousAt.comp
      (f := p) (x := t) hp.continuousAt).continuousWithinAt
  have hqC : ContinuousOn q (Icc 0 1) := by
    obtain ⟨U,hU,hKU,huU⟩ := hu.2.1
    exact (boundarySlope_contDiffOn hU huU).continuousOn.comp hp.continuousOn
      (fun t ht => hKU (hpm t ht))
  have hv1 : v 1 = 0 := by
    simpa [v,p] using hu.2.2.2.2 _ hz
  have hq0 : q 0 = 0 := by simp [q,p,boundarySlope]
  have heq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : q t = t * deriv v t := by
    have hs : ‖p t‖ ^ 2 ∈ Ioo (0 : ℝ) 1 := by rwa [hps t ht.1.le]
    have h := disc_profile_slope hs hv he
    rw [hps t ht.1.le] at h
    exact h
  have hODE (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt v (deriv v t) t ∧ q t = t * deriv v t ∧
      HasDerivAt q (μ * Real.exp (-v t)) t := by
    refine ⟨((hv _ ht).differentiableAt (by simp)).hasDerivAt,heq t ht,?_⟩
    apply (disc_profile_flux_deriv hu hv he ht (hps t ht.1.le)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact heq s hs
  obtain ⟨ha,hlt,hE⟩ := radial_flux_identity hu.1 hvC hqC hv1 hq0 hODE
  refine hu.radial_of_euler_identity ha (by norm_num; exact hlt) ?_
  intro x hx
  have hxn : ‖x‖ < 1 := by simpa [unitBall] using hx
  have hs : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  have hslope : boundarySlope u x = q (‖x‖ ^ 2) := by
    by_cases h : x = 0
    · simp [h,hq0,boundarySlope]
    have hi : ‖x‖ ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨pow_pos (norm_pos_iff.mpr h) _, hs⟩
    exact (disc_profile_slope hi hv he).trans (heq _ hi).symm
  have h := hslope.trans (hE _ ⟨sq_nonneg _,hs.le⟩)
  rw [← he x (ball_subset_closedBall hx),boundarySlope] at h
  norm_num [expWeight]
  linarith only [h]

/-- The prescribed mass determines every radial solution on the closed disc. -/
theorem disc_classification_of_radial (hu : Solution Λ u)
    (hr : ∀ x ∈ closedUnitBall 1, ∀ y ∈ closedUnitBall 1, ‖x‖ = ‖y‖ → u x = u y) :
    0 < Λ ∧ Λ < criticalMass 1 ∧
    EqOn u (radialPotential 1 (parameter 1 Λ)) (closedUnitBall 1) := by
  obtain ⟨b,hb,heq,hμ⟩ := disc_radial_parameter hu.2 hr
  have hz : Z (radialPotential 1 b) = Z u := by
    unfold Z
    apply setIntegral_congr_fun isOpen_ball.measurableSet
    intro x hx
    exact congrArg (fun y => Real.exp (-y)) (heq (ball_subset_closedBall hx)).symm
  have hs : Solution Λ (radialPotential 1 b) := by
    refine ⟨hu.1,?_⟩
    rw [hz,hμ]
    exact radial_isSolution 1 hb
  have hm := (radial_mass (by decide : 0 < 1) hb).mp hs
  obtain ⟨hlt,hb'⟩ := coupling (by decide : 0 < 1) hb hm
  exact ⟨hu.1,hlt,hb' ▸ heq⟩

end PaperAudit

#print axioms PaperAudit.disc_classification_of_radial
