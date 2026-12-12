import CriticalMT.Paper
import CriticalMT.Disc
import CriticalMT.Capacity
import CriticalMT.FiniteMass
import CriticalMT.PowerSharp
import KEBallComparator.Solution

/-!
# The sharp critical Moser–Trudinger inequality

The higher-dimensional proof consumes the checked logarithmic inequality
from KE-ball. On the disc we instead use the weak Green kernel estimate.
-/

set_option autoImplicit false

open MeasureTheory Metric Set TopologicalSpace KEBall KEBall.BedfordTaylor KEBall.Cegrell
open KEBall.MoserTrudinger PshLines
open PshLines.FirstPass (ComplexModel)
open scoped ContDiff ENNReal

namespace CriticalMT

variable {n : ℕ} {Ω W : Opens (ComplexModel n)} {R : ℝ} {u : ComplexModel n → ℝ}

theorem keBall_log (hn : 2 ≤ n) : LogBound n :=
  fun {_} hu => KEBallComparator.Targets.criticalInequality n hn _ hu

/-- Volume versus Bedford–Taylor capacity with the manuscript normalization. -/
theorem volume_capacity (hn : 0 < n) {K : Set (ComplexModel n)}
    (hK : IsCompact K) (hKB : K ⊆ complexUnitBall n) :
    (ballVolume K).toReal ≤
      if paperCapacity K = 0 then 0
      else Real.exp (harmonicConstant n - 2 * Real.pi * n / paperCapacity K ^ (1 / (n:ℝ))) :=
  volume_capacity_of_log hn keBall_log hK hKB

/-- The strict sublevel estimate in terms of a common bound on the
Monge–Ampère masses of a decreasing E₀ approximation. -/
theorem sublevel_volume (hn : 0 < n) (hR : 0 < R)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    {v : ComplexModel n → EReal} {M s : ℝ}
    (hM : 0 < M) (a : MassApproximation Ω v M) (hs : 0 < s) :
    volume {x ∈ Ω | v x < ((-s : ℝ) : EReal)} ≤ volume (ball (0 : ComplexModel n) R) *
      ENNReal.ofReal (Real.exp (harmonicConstant n - 2 * Real.pi * n * s / M ^ (1 / (n:ℝ)))) :=
  finite_mass_of_log hn keBall_log hR hΩ hM a hs

/-- The endpoint in the finite-energy class on the ball. -/
theorem critical_ball (hn : 0 < n)
    {v : ComplexModel n → EReal} (hv : IsE1 (complexUnitBall n) v) (hE : energy hv ≤ 1) :
    criticalIntegral (n:ℝ) v ≤
      ENNReal.ofReal (criticalConstant n * Real.exp (harmonicConstant n)) := by
  by_cases h : n = 1
  · subst n
    rw [Nat.cast_one, show harmonicConstant 1 = 1 by simp [harmonicConstant]]
    exact critical_disc hv hE
  · exact critical_of_log hn (keBall_log (by omega)) hv hE

/-- Critical Moser–Trudinger on a bounded domain with Euclidean measure.
No symmetry, connectedness or regular boundary is needed for this E₀ form. -/
theorem critical_domain (hn : 0 < n) (hR : 0 < R)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (hu : IsE0 Ω u) (hne : ∃ z ∈ Ω, u z ≠ 0) :
    (∫⁻ z in (Ω : Set (ComplexModel n)),
      ENNReal.ofReal (Real.exp (paperAlpha n *
        |u z / paperNorm n (boundedEnergy hu)| ^ (((n:ℝ)+1)/n))) ∂volume) ≤
      volume (ball (0 : ComplexModel n) R) *
        ENNReal.ofReal (criticalConstant n * Real.exp (harmonicConstant n)) :=
  paper_of_ball hn (critical_ball hn) hR hΩ hu hne

/-- The main theorem stated for nonzero smooth PSH functions with zero
boundary values, in the normalization of the manuscript. -/
theorem critical_moser_trudinger (hn : 0 < n) (hR : 0 < R)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (hW : closure (Ω : Set (ComplexModel n)) ⊆ W) (hs : ContDiffOn ℝ ∞ u W)
    (hpsh : PlurisubharmonicOn (fun z => (u z : EReal)) Ω)
    (hz : EqOn u 0 (frontier (Ω : Set (ComplexModel n))))
    (hne : ∃ z ∈ Ω, u z ≠ 0) :
    let hu := smooth_memE0 hΩ hW hs hpsh hz
    (∫⁻ z in (Ω : Set (ComplexModel n)),
      ENNReal.ofReal (Real.exp (paperAlpha n *
        (-u z / paperNorm n (boundedEnergy hu)) ^ (((n:ℝ)+1)/n))) ∂volume) ≤
      volume (ball (0 : ComplexModel n) R) *
        ENNReal.ofReal (criticalConstant n * Real.exp (harmonicConstant n)) := by
  let hu := smooth_memE0 hΩ hW hs hpsh hz
  have hp := paperNorm_pos n (energy_pos_of_nonzero hn hΩ hu hne) (boundedEnergy_lt_top hu)
  refine le_trans ?_ (critical_domain hn hR hΩ hu hne)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z h
  rw [abs_div, abs_of_nonpos (nonpositive_bounded hn hΩ hu z h), abs_of_pos hp]

end CriticalMT

