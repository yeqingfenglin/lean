import CriticalMT.Threshold
import CriticalMT.SublevelSharp
import CriticalMT.DiscLog
import CriticalMT.LogDomain
import CriticalMT.MeanField
import CriticalMT.WeakContinuity
import CriticalMT.WeakUniqueness
import CriticalMT.DiscPohozaev
import PaperResults
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! A build failure here means that a target used an unexpected axiom. -/

open Lean Elab Command

elab "audit_result " n:ident : command => do
  let name ← liftCoreM <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo n
  let axioms ← Lean.collectAxioms name
  for ax in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "{name} uses unexpected axiom {ax}"
  logInfo m!"{name} verified with {axioms}"

/- Audit every declaration in every project module, including private lemmas. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let targets : List Name := [`Boundary, `Compact, `ComplexDivergence, `DefiningFunction, `DirichletApprox, `DirichletEnergy, `DiscBridge, `DiscConsequences, `DiscPlane, `DiscRadial, `DiscSlide, `Domain, `HalfLine, `LimitRay, `LogDomainAll, `LogReduction, `MeanFieldAll, `Moment, `Moser, `MoserInterval, `MoserLevels, `PaperResults, `PolarBase, `PolarCut, `PolarDerivative, `PolarMirror, `PolarStep, `PolarSymmetry, `Profile, `RadialClassification, `RadialFinish, `RadialODE, `RadialProfile, `RayAverage, `RayEstimate, `Rearrange, `WeakApprox, `WeakBase, `WeakFinish, `WeakProfile, `WeakRadial, `WeakRadialUnique, `WeakSlide]
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut localNames : NameSet := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`CriticalMT).isPrefixOf m || (`PDEWeak).isPrefixOf m || targets.contains m then
      modules := modules + 1
      for c in data.constants do
        localNames := localNames.insert c.name
        declarations := declarations + 1
        let axioms ← liftCoreM <| Lean.collectAxioms c.name
        for ax in axioms do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{c.name} in {m} uses unexpected axiom {ax}"
  unless modules == 201 do
    throwError "Expected 201 project modules, found {modules}"
  logInfo m!"Checked {declarations} declarations across {modules} project modules."
  -- An axiom check alone does not distinguish the two regularity arguments.
  -- Trace the local constants in the types and proof terms of the final results.
  let forbidden : List Name :=
    [``PDEWeak.ShortTimeSmoothing, ``PDEWeak.SmoothCompatibleExistence,
     ``PDEWeak.DoSliceEstimate, ``PDEWeak.DoHigherEstimates, ``PDEWeak.do_smoothing,
     ``PDEWeak.shortTimeSmoothing_of_compatible, ``PDEWeak.weak_regular_of_slice,
     ``PDEWeak.weak_smooth_representative]
  let mut pending := [``PDEWeak.BoundedSolution.regular, ``PDEWeak.weak_regular,
    ``PDEWeak.weak_existence_iff_unconditional, ``PaperAudit.weak_classification_all,
    ``PaperAudit.weak_unique_all, ``PaperAudit.bounded_unique_all]
  let mut visited : NameSet := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if visited.contains name then continue
    visited := visited.insert name
    if forbidden.contains name then
      throwError "The elliptic proof depends on {name}"
    let some ci := env.find? name | throwError "Missing declaration {name}"
    for dep in ci.getUsedConstantsAsSet do
      if localNames.contains dep then pending := dep :: pending
  unless visited.contains ``PDEWeak.FixedDatum.regularity &&
         visited.contains ``PDEWeak.BoundedSolution.smooth_of_holder_slice do
    throwError "Missing elliptic regularity or bootstrap step"
  logInfo m!"The regularity, existence, classification and uniqueness proofs use the elliptic estimates and bootstrap. No listed parabolic smoothing input occurs in their local dependencies."

audit_result CriticalMT.critical_moser_trudinger
audit_result CriticalMT.critical_domain
audit_result CriticalMT.critical_ball
audit_result CriticalMT.critical_disc
audit_result CriticalMT.volume_capacity
audit_result CriticalMT.ballCapacity_lt_top
audit_result CriticalMT.sublevel_volume
audit_result CriticalMT.paper_sharp
audit_result CriticalMT.paper_sharp_euclidean
audit_result CriticalMT.paper_power_sharp
audit_result CriticalMT.supercritical_unbounded_of_pos
audit_result CriticalMT.energy_increment
audit_result CriticalMT.endpoint_of_twoLevels
audit_result CriticalMT.domainEnergy_ball
audit_result CriticalMT.domainEnergy_eq_iSup
audit_result CriticalMT.tendsto_boundedEnergy
audit_result CriticalMT.critical_domain_sublevel
audit_result CriticalMT.critical_domain_energy
audit_result CriticalMT.E1_ae_ne_bot
audit_result CriticalMT.critical_domain_real
audit_result CriticalMT.domainEnergy_eq_integral
audit_result CriticalMT.domainEnergy_real
audit_result CriticalMT.domainMA_ball
audit_result CriticalMT.tendsto_domainMA
audit_result CriticalMT.tendsto_weighted_domainMA
audit_result CriticalMT.critical_domain_integral
audit_result CriticalMT.critical_E1_any_center
audit_result CriticalMT.critical_smooth_any_center
audit_result CriticalMT.domain_coefficient_sharp
audit_result CriticalMT.domain_power_sharp
audit_result CriticalMT.domain_log_sharp
audit_result CriticalMT.uniform_iff
audit_result CriticalMT.volume_capacity_sharp
audit_result CriticalMT.compact_weighted_comparison
audit_result CriticalMT.FiniteMass.tendsto_wt
audit_result CriticalMT.FiniteMass.dense_tests
audit_result CriticalMT.FiniteMass.tendsto_measures
audit_result CriticalMT.FiniteMass.no_boundary_loss
audit_result CriticalMT.FiniteMass.IsF.tendsto_MA
audit_result CriticalMT.FiniteMass.IsF.MA_eq_domainMA
audit_result CriticalMT.FiniteMass.IsF.sublevel
audit_result CriticalMT.FiniteMass.sublevel_sharp
audit_result CriticalMT.log_endpoint
audit_result CriticalMT.log_additive_iff
audit_result CriticalMT.log_finite_energy
audit_result CriticalMT.disc_deficit
audit_result CriticalMT.disc_additive_lower
audit_result CriticalMT.disc_log_bound
audit_result CriticalMT.sharp_log_coefficient
audit_result CriticalMT.MeanField.explicit_solution
audit_result CriticalMT.MeanField.mass_eq
audit_result CriticalMT.MeanField.existence_iff
audit_result CriticalMT.MeanField.classification
audit_result CriticalMT.MeanField.uniqueness
audit_result CriticalMT.tail_extinction
audit_result CriticalMT.uniform_extinction
audit_result CriticalMT.Weak.capacity_le_tail
audit_result CriticalMT.Weak.tail_volume
audit_result CriticalMT.Weak.rhsTail_tendsto
audit_result CriticalMT.Weak.tail_bound
audit_result CriticalMT.Weak.bounded
audit_result CriticalMT.Weak.real_valued
audit_result CriticalMT.Weak.MA_eq_bounded
audit_result CriticalMT.Weak.layer_comparison
audit_result CriticalMT.Weak.barrier_exists
audit_result CriticalMT.Weak.barrier_le
audit_result CriticalMT.Weak.boundary_control
audit_result CriticalMT.Weak.mem_E0
audit_result CriticalMT.Weak.boundary_zero
audit_result CriticalMT.Weak.smooth_to_weak
audit_result CriticalMT.Weak.explicit_weak_solution
audit_result CriticalMT.Weak.Z_pos
audit_result CriticalMT.Weak.Solution.mass_eq
audit_result CriticalMT.Weak.Solution.of_smooth
audit_result CriticalMT.Weak.explicit_solution
audit_result CriticalMT.Weak.add_ge
audit_result CriticalMT.Weak.near_test
audit_result CriticalMT.Weak.gap_volume
audit_result CriticalMT.Weak.stability
audit_result CriticalMT.Weak.continuous_of_density
audit_result CriticalMT.Weak.Solution.interior
audit_result CriticalMT.Weak.Solution.continuous
audit_result CriticalMT.Weak.Solution.agrees
audit_result CriticalMT.Weak.Z_antitone
audit_result CriticalMT.Weak.ratio_ordered
audit_result CriticalMT.Weak.ordered_le
audit_result CriticalMT.Weak.uniqueness_of_depth
audit_result CriticalMT.Weak.classification_of_depth
audit_result CriticalMT.MeanField.disc_first_moment
audit_result CriticalMT.MeanField.disc_second_moment
audit_result CriticalMT.MeanField.disc_deficit
audit_result CriticalMT.MeanField.disc_necessary
audit_result CriticalMT.MeanField.existence_iff_of_pos

audit_result PaperAudit.fullLog
audit_result PaperAudit.disc_log
audit_result PaperAudit.moser_lemma
audit_result PaperAudit.log_domain
audit_result PaperAudit.log_domain_smooth
audit_result PaperAudit.log_domain_smooth_sharp_of_collar
audit_result PaperAudit.uniform_iff_all_neighbourhoods
audit_result PaperAudit.smooth_existence_unique_iff
audit_result PaperAudit.smooth_classification
audit_result PaperAudit.smooth_boundary_normal
audit_result PaperAudit.complex_divergence
audit_result PaperAudit.disc_boundary_mass
audit_result PaperAudit.disc_approx
audit_result PaperAudit.disc_weak_regularity
audit_result PaperAudit.disc_weak_existence_iff
audit_result PaperAudit.disc_weak_classification
audit_result PaperAudit.disc_weak_unique
audit_result PaperAudit.disc_bounded_unique
audit_result PaperAudit.disc_bounded_regular
audit_result PaperAudit.disc_bounded_existence_iff
audit_result PaperAudit.disc_weak_uniform_positivity
audit_result PaperAudit.weakClassification_iff
audit_result PaperAudit.weak_classification_after_smoothing
audit_result PaperAudit.weak_classification_after_slice
audit_result PDEWeak.BoundedSolution.closed_smooth
audit_result PDEWeak.BoundedSolution.regular
audit_result PDEWeak.weak_regular
audit_result PDEWeak.weak_do_smoothing
audit_result PDEWeak.weak_existence_iff_unconditional
audit_result PaperAudit.weak_classification_all
audit_result PaperAudit.weak_unique_all
audit_result PaperAudit.bounded_unique_all

#print PaperAudit.WeakClassification
#check PDEWeak.BoundedSolution.regular
#check PDEWeak.weak_regular
#check PDEWeak.weak_existence_iff_unconditional
#check PaperAudit.weak_classification_all
#check PaperAudit.weak_unique_all
#check PaperAudit.bounded_unique_all
