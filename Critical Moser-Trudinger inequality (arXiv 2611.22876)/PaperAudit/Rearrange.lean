import Moment
import PolarStep
import PolarSymmetry
import LimitRay
import DiscBridge

/-!
# The logarithmic endpoint on the disc

Minimize the first spatial moment among limits with a fixed exponential
integral. Every inward polarization preserves this integral and strictly
decreases the moment if it moves any values. The minimizer is radial.
The ray estimate applies through approximants, so no differentiability
of the minimizer is required.
-/

set_option autoImplicit false
open KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
open CriticalMT MeasureTheory Set

namespace PaperAudit

theorem rearrange {L B : ℝ} {w : E 1 → ℝ} (hw : GoodTest L B w) :
    ∃ g ∈ limits L B, (∀ x y : E 1, ‖x‖ = ‖y‖ → g x = g y) ∧
      (∫ x in unitBall 1, Real.exp (w x) ∂volume0 1) =
        ∫ x in unitBall 1, Real.exp (g x) ∂volume0 1 := by
  let f : DiscMap := ⟨w,hw.smooth.continuous⟩
  have hf : f ∈ limits L B := subset_closure (show f ∈ tests L B from hw)
  let _ : CompactSpace (limits L B) := isCompact_iff_compactSpace.mp (limits_compact L B)
  let K := {v : limits L B | gain v.val = gain f}
  have hk : IsCompact K := (isClosed_eq (continuousOn_iff_continuous_domRestrict.mp
    (gain_cont L B)) (continuous_const (y := gain f))).isCompact
  have hc : Continuous (fun v : limits L B => moment v.val) :=
    continuousOn_iff_continuous_domRestrict.mp (moment_cont L B)
  obtain ⟨g,hg,hmin⟩ := hk.exists_isMinOn ⟨⟨f,hf⟩,rfl⟩ hc.continuousOn
  change gain g.val = gain f at hg
  refine ⟨g.val,g.property,?_,?_⟩
  · apply radial_of_order g.val.continuous
    intro e he t ht
    obtain ⟨v,hv,hp⟩ := limits_pol (e:=e) (t:=t) g.property
      (fun _ hu _ hε => polar_step he ht hu hε)
    have hK : (⟨v,hv⟩ : limits L B) ∈ K := (pol_gain g.property hv he ht hp).symm.trans hg
    exact ordered_of_moment g.property hv he ht hp (hmin hK)
  · exact (normalized_gain hf).trans (by rw [normalized_gain g.property, hg])

theorem good_log {L B : ℝ} {w : E 1 → ℝ} (hw : GoodTest L B w) :
    (∫ x in unitBall 1, Real.exp (w x) ∂volume0 1) ≤ Real.exp (1+B/(16*Real.pi)) := by
  obtain ⟨g,hg,hr,he⟩ := rearrange hw
  exact he.trans_le (limit_radial hg hr)

/-- Theorem 1.2, including sharpness of both constants for all n ≥ 1. -/
theorem fullLog : FullLog := fullLog_of_good (fun hw => good_log hw)

/-- The previously missing case n = 1, with no symmetry or regularity input. -/
theorem disc_log {u : ComplexModel 1 → EReal} (hu : IsE1 (complexUnitBall 1) u) :
    meanExp u < ⊤ ∧ Real.log (meanExp u).toReal ≤
      logCoefficient 1 * paperEnergy hu + 1 :=
  disc_endpoint_of_smooth (fullLog_iff.mp fullLog) hu

end PaperAudit

#print axioms PaperAudit.fullLog
#print axioms PaperAudit.disc_log
