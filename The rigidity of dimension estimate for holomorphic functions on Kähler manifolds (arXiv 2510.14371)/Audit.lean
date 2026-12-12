import KahlerRigidity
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
    if (`KahlerRigidity).isPrefixOf m then
      modules := modules + 1
      for c in data.constants do
        declarations := declarations + 1
        let axioms ← liftCoreM <| Lean.collectAxioms c.name
        for ax in axioms do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{c.name} in {m} uses unexpected axiom {ax}"
  unless modules == 19 do
    throwError "Expected 19 project modules, found {modules}"
  logInfo m!"Checked {declarations} declarations across {modules} project modules."

audit_result KahlerRigidity.polynomial_of_growth
audit_result KahlerRigidity.harmonic_dimension
audit_result KahlerRigidity.exists_extremal_coefficient
audit_result KahlerRigidity.iterate_splitting
audit_result KahlerRigidity.affine_of_holomorphic_lift
audit_result KahlerRigidity.affine_deck_bound
audit_result KahlerRigidity.flat_cover_simply_connected
audit_result KahlerRigidity.first_rigidity
audit_result KahlerRigidity.biholomorphic_isometry
audit_result KahlerRigidity.compactFactorEquiv
audit_result KahlerRigidity.harmonic_space_bound
audit_result KahlerRigidity.volume_growth_of_limit_alternative
audit_result KahlerRigidity.second_rigidity_of_limit_alternative
audit_result KahlerRigidity.weighted_dimension
