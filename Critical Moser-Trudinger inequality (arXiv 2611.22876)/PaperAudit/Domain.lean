import Rearrange
import LogDomainAll

/-! The domain estimates with the ball inequality discharged. -/

set_option autoImplicit false
open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff
open KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
open CriticalMT

namespace PaperAudit
variable {n : ℕ} {Ω W : Opens (ComplexModel n)} {R : ℝ}
  {v : ComplexModel n → EReal} {u : ComplexModel n → ℝ}

theorem log_domain (hn : 0 < n) (hR : 0 < R) {a : ComplexModel n}
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball a R) (hv : IsE1 Ω v) :
    (∫⁻ z in (Ω : Set (ComplexModel n)), EReal.exp (-v z)) ≤
      volume (ball (0 : ComplexModel n) R) * ENNReal.ofReal (Real.exp
        (energyCoefficient n * (∫⁻ z, (-v z).toENNReal ∂domainMA hv).toReal + harmonicConstant n)) :=
  log_domain_of_full fullLog hn hR hΩ hv

theorem log_domain_smooth (hn : 0 < n) (hR : 0 < R)
    {a : ComplexModel n} (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball a R)
    (hne : (Ω : Set (ComplexModel n)).Nonempty)
    (hW : closure (Ω : Set (ComplexModel n)) ⊆ W) (hs : ContDiffOn ℝ ∞ u W)
    (hp : PshLines.PlurisubharmonicOn (fun z => (u z : EReal)) Ω)
    (hz : EqOn u 0 (frontier (Ω : Set (ComplexModel n)))) :
    Real.log ((∫ z in (Ω : Set (ComplexModel n)), Real.exp (-u z)) /
        (volume (Ω : Set (ComplexModel n))).toReal) ≤
      logCoefficient n * ((2 * Real.pi)^n / ((n : ℝ) + 1) *
        (boundedEnergy (smooth_memE0 (origin_bound a hΩ) hW hs hp hz)).toReal) +
        harmonicConstant n +
        Real.log ((volume (ball (0 : ComplexModel n) R)).toReal /
          (volume (Ω : Set (ComplexModel n))).toReal) :=
  log_domain_smooth_of_full fullLog hn hR hΩ hne hW hs hp hz

end PaperAudit

#print axioms PaperAudit.log_domain
#print axioms PaperAudit.log_domain_smooth
