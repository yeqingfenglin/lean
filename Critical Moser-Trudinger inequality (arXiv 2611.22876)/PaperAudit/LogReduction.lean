import CriticalMT.DiscLog
import CriticalMT.Paper
import KEBall.MoserTrudingerSmoothToFiniteEnergy

/-!
# Exact reduction of Theorem 1.2 of arXiv:2611.22876v2

This module reduces the estimate to smooth zero-boundary PSH functions
on the disc, with no symmetry assumption. The equivalence includes
exponential integrability and optimality of both constants in every positive
complex dimension. The module Rearrange proves the required disc bound.
-/

set_option autoImplicit false
open Filter Metric Set TopologicalSpace
open scoped ContDiff ENNReal Topology
open KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger
open PshLines CriticalMT
open PshLines.FirstPass (ComplexModel)

namespace PaperAudit

/-- Smooth on a neighborhood of the closed disc, PSH inside and zero on the
circle. The bounded and finite-energy class memberships are consequences. -/
def DiscSmoothUpper : Prop :=
  ∀ (u : ComplexModel 1 → ℝ) (W : Opens (ComplexModel 1))
    (hW : closure (complexUnitBall 1 : Set (ComplexModel 1)) ⊆ W)
    (hs : ContDiffOn ℝ ∞ u W)
    (hp : PlurisubharmonicOn (fun z => (u z : EReal)) (complexUnitBall 1))
    (hz : EqOn u 0 (frontier (complexUnitBall 1 : Set (ComplexModel 1)))),
    Real.log (meanExp (fun z => (u z : EReal))).toReal ≤
      logCoefficient 1 * paperEnergy
        (smooth_memE0 (R := 1) Subset.rfl hW hs hp hz).isE1 + 1

/-- The normalized logarithmic bound and both sharpness statements.
The competing coefficients and constants range over all real numbers. -/
def FullLog : Prop :=
  ∀ n : ℕ, 0 < n →
    (∀ (u : ComplexModel n → EReal) (hu : IsE1 (complexUnitBall n) u),
      meanExp u < ⊤ ∧ Real.log (meanExp u).toReal ≤
        logCoefficient n * paperEnergy hu + harmonicConstant n) ∧
    (∀ A : ℝ, (∃ C : ℝ, ∀ (u : ComplexModel n → EReal) (hu : IsE1 (complexUnitBall n) u),
      Real.log (meanExp u).toReal ≤ A * paperEnergy hu + C) ↔ logCoefficient n ≤ A) ∧
    (∀ C : ℝ, (∀ (u : ComplexModel n → EReal) (hu : IsE1 (complexUnitBall n) u),
      Real.log (meanExp u).toReal ≤ logCoefficient n * paperEnergy hu + C) ↔
        harmonicConstant n ≤ C)

/-- In the normalization of the KE-ball variational functional, testing
the asserted logarithmic estimate at twice a smooth potential gives the
upper bound 1/2 at inverse temperature 2. -/
private theorem disc_functional_smooth (h : DiscSmoothUpper)
    {q : ComplexModel 1 → ℝ} (hq : IsE0 (complexUnitBall 1) q)
    (hs : ContDiff ℝ ∞ q) :
    finiteEnergyFunctional 2 hq.isE1 ≤ ((1/2 : ℝ) : EReal) := by
  have hn : 0 < (1 : ℕ) := by decide
  have h₂ : 0 < (2 : ℝ) := by norm_num
  have hd := hq.const_mul h₂
  have hz : EqOn (fun z => 2 * q z) 0
      (frontier (complexUnitBall 1 : Set (ComplexModel 1))) := by
    intro z hfront
    let B := (complexUnitBall 1 : Set (ComplexModel 1))
    let : NeBot (𝓝[B] z) :=
      mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hfront)
    exact tendsto_nhds_unique
      ((continuous_const.mul hs.continuous).continuousWithinAt (s := B) (x := z))
      (hd.boundary _ hfront)
  have hb := h (fun z => 2 * q z) ⊤ (subset_univ _)
    (contDiff_const.mul hs).contDiffOn hd.psh hz
  have hf := (disc_log_bound hd.isE1).1
  rw [meanExp_eq, log_energy_eq, energy_eq_boundedEnergy hn hd,
    boundedEnergy_const_mul hq h₂, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg h₂.le _)] at hb
  rw [meanExp_eq] at hf
  simp only [EReal.coe_mul, exponentialIntegral_const_mul, mul_one] at hb hf
  rw [finiteEnergyFunctional, if_neg hf.ne, EReal.coe_le_coe_iff,
    energy_eq_boundedEnergy hn hq]
  norm_num [energyCoefficient] at hb ⊢
  linarith

/-- The smooth bound suffices for arbitrary finite-energy potentials on
the disc, including those taking the value minus infinity on a pole set.
The inverse rescaling uses degree-two homogeneity of the energy. -/
theorem disc_endpoint_of_smooth (h : DiscSmoothUpper)
    {u : ComplexModel 1 → EReal} (hu : IsE1 (complexUnitBall 1) u) :
    meanExp u < ⊤ ∧ Real.log (meanExp u).toReal ≤
      logCoefficient 1 * paperEnergy hu + 1 := by
  have hn : 0 < (1 : ℕ) := by decide
  have hhalf : 0 < (1/2 : ℝ) := by norm_num
  have hb := finiteEnergyFunctional_le_of_smooth_bound hn
    (by norm_num : 0 < (2 : ℝ)) (C := 1/2)
    (fun hq hs _ => disc_functional_smooth h hq hs) (hu.const_mul hhalf)
  have hf := (disc_log_bound hu).1
  refine ⟨hf, ?_⟩
  rw [meanExp_eq] at hf
  rw [finiteEnergyFunctional, exponentialIntegral_const_mul,
    show (1/2 : ℝ) * 2 = 1 by norm_num, if_neg hf.ne, EReal.coe_le_coe_iff,
    energy_const_mul hn hu hhalf, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hhalf.le _)] at hb
  rw [meanExp_eq, log_energy_eq]
  norm_num [energyCoefficient] at hb ⊢
  linarith

/-- No assumptions about the parabolic equation, extremizers or symmetry
are needed for this equivalence. -/
theorem fullLog_iff : FullLog ↔ DiscSmoothUpper := by
  constructor
  · intro h u W hW hs hp hz
    have hu := smooth_memE0 (R := 1) Subset.rfl hW hs hp hz
    simpa only [show harmonicConstant 1 = 1 by simp [harmonicConstant]] using
      ((h 1 (by decide)).1 _ hu.isE1).2
  intro h n hn
  refine ⟨?_, sharp_log_coefficient hn, ?_⟩
  · intro u hu
    by_cases he : n = 1
    · subst n
      rw [show harmonicConstant 1 = 1 by simp [harmonicConstant]]
      exact disc_endpoint_of_smooth h hu
    exact log_endpoint (by omega) hu
  · intro C
    by_cases he : n = 1
    · subst n
      rw [show harmonicConstant 1 = 1 by simp [harmonicConstant]]
      exact ⟨fun hc => disc_additive_lower hc, fun hc _ hu =>
        (disc_endpoint_of_smooth h hu).2.trans (add_le_add_right hc _)⟩
    exact log_additive_iff (by omega) C

end PaperAudit

#print axioms PaperAudit.disc_endpoint_of_smooth
#print axioms PaperAudit.fullLog_iff
