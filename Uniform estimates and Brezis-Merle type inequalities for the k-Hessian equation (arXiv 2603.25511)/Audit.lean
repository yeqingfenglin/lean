import HessianEstimates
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
    if (`HessianEstimates).isPrefixOf m then
      modules := modules + 1
      for c in data.constants do
        declarations := declarations + 1
        let axioms ← liftCoreM <| Lean.collectAxioms c.name
        for ax in axioms do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{c.name} in {m} uses unexpected axiom {ax}"
  unless modules == 16 do
    throwError "Expected 16 project modules, found {modules}"
  logInfo m!"Checked {declarations} declarations across {modules} project modules."

audit_result HessianEstimates.Endpoint.laplacian_potential
audit_result HessianEstimates.Endpoint.mass
audit_result HessianEstimates.Endpoint.square_lower
audit_result HessianEstimates.Endpoint.no_strong_endpoint
audit_result HessianEstimates.Boundary.admissible_weight
audit_result HessianEstimates.Boundary.exp_counterexample
audit_result HessianEstimates.Classical.S_one
audit_result HessianEstimates.Classical.nonpositive
audit_result HessianEstimates.ComparisonData.capacity_bound
audit_result HessianEstimates.ComparisonData.weak_bound
audit_result HessianEstimates.ComparisonData.brezis_merle
audit_result HessianEstimates.Classical.subcritical
audit_result HessianEstimates.Classical.critical
audit_result HessianEstimates.de_giorgi
audit_result HessianEstimates.Classical.shift_region
audit_result HessianEstimates.Classical.abp_of_barriers
audit_result HessianEstimates.Classical.G_mono
audit_result HessianEstimates.Classical.MeanField.functional_identity
audit_result HessianEstimates.Classical.MeanField.uniform_energy
audit_result HessianEstimates.concentration
audit_result HessianEstimates.Classical.MeanField.energy_of_partition_bound
