import CriticalMT.DomainLimit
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
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`CriticalMT).isPrefixOf m then
      modules := modules + 1
      for c in data.constants do
        declarations := declarations + 1
        let axioms ← liftCoreM <| Lean.collectAxioms c.name
        for ax in axioms do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{c.name} in {m} uses unexpected axiom {ax}"
  unless modules == 49 do
    throwError "Expected 49 project modules, found {modules}"
  logInfo m!"Checked {declarations} declarations across {modules} project modules."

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
