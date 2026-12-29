import RigidityCompactness
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
# Axiom and dependency checks

Check every declaration in the local imports. Separately traverse the
actual proof terms for the compactness route, then check all local type
and value references for dependencies on the fixed-ball proof.
-/

open Lean Elab Command
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  let mut cc : Nat := 0
  let mut paper : Nat := 0
  let mut apps : Nat := 0
  let mut roots : Nat := 0
  let mut entries : Nat := 0
  let mut compiled : Array Name := #[]
  let mut localDecls : Std.HashMap Name ConstantInfo := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`CheegerColding).isPrefixOf m then cc := cc + 1
    else if (`KahlerRigidity).isPrefixOf m then paper := paper + 1
    else if (`Applications).isPrefixOf m then apps := apps + 1
    else if m == `RigidityCompactness then roots := roots + 1
    else continue
    for c in data.constants do
      if !c.isAxiom && (c.isPartial || c.isUnsafe) && c.name.getString! == "_unsafe_rec" then
        compiled := compiled.push c.name
      else if c.isAxiom || c.isPartial || c.isUnsafe then
        throwError "Unexpected local declaration {c.name} in {m}, unsafe={c.isUnsafe}, partial={c.isPartial}, axiom={c.isAxiom}"
      entries := entries + 1
      localDecls := localDecls.insert c.name c
      for ax in (← liftCoreM <| Lean.collectAxioms c.name) do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{m} declaration {c.name} depends on {ax}"
  unless cc == 353 && paper == 135 && apps == 6 && roots == 1 do
    throwError "Unexpected module counts {cc}, {paper}, {apps}, {roots}"
  logInfo m!"Checked {entries} entries with {localDecls.size} distinct names in {cc+paper+apps+roots} modules."
  logInfo "Allowed axioms are propext, Classical.choice and Quot.sound."
  let walk (root : Name) (bodyOnly : Bool) : CommandElabM NameSet := do
    unless localDecls.contains root do throwError "Missing root {root}"
    let mut todo := #[root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      let some c := localDecls[n]? | continue
      seen := seen.insert n
      if bodyOnly then
        if let some v := c.value? true then
          for dep in v.getUsedConstants do
            unless seen.contains dep do todo := todo.push dep
      else
        for dep in c.getUsedConstantsAsSet do
          unless seen.contains dep do todo := todo.push dep
    return seen
  let root := ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8_via_compactness
  let bodies ← walk root true
  let full ← walk root false
  for n in compiled do
    let some original := localDecls[n.getPrefix]? | throwError "No logical definition for {n}"
    if original.isUnsafe || original.isPartial || full.contains n then
      throwError "Unexpected compiled dependency {n}"
  logInfo m!"Compiler recursion helpers outside the proof graph total {compiled.size}."
  let required := #[
    ``CheegerColding.ricci_uniform_nets,
    ``CheegerColding.exists_pointed_limit_of_nets,
    ``CheegerColding.ricci_compactness,
    ``CheegerColding.PointedLimit.renormalized_volume,
    ``CheegerColding.MeasuredLimit.ae_regular_rank,
    ``CheegerColding.ricci_measured_compactness,
    ``CheegerColding.BlowDown.measured_subsequence,
    ``CheegerColding.BlowDown.Approximates.shifted_collapse,
    ``CheegerColding.BlowDown.Approximates.collapsing_diagonal,
    ``CheegerColding.BlowDown.Approximates.euclidean_unit,
    ``CheegerColding.BlowDown.Approximates.euclidean_measured,
    ``CheegerColding.BlowDown.Approximates.euclidean_diagonal,
    ``CheegerColding.BlowDown.compactness_at_infinity,
    ``CheegerColding.KahlerBridge.weak_volume,
    ``KahlerRigidity.Liu.ParallelComplexStructure.compactness_at_infinity,
    ``KahlerRigidity.Liu.ParallelComplexStructure.collapsed_measured_limit,
    ``KahlerRigidity.Liu.ParallelComplexStructure.mean_stable,
    ``KahlerRigidity.Liu.ParallelComplexStructure.holomorphic_compactness,
    ``KahlerRigidity.Liu.ParallelComplexStructure.collapsed_holomorphic_limit,
    ``KahlerRigidity.CheegerColding.normalized_limit_polynomials,
    ``KahlerRigidity.CheegerColding.BlowDown.limit_family,
    ``KahlerRigidity.CheegerColding.HolomorphicLimitFamily.gradient_pairing,
    ``KahlerRigidity.CheegerColding.isotropic_family_bound]
  for n in required do
    unless bodies.contains n do throwError "Missing proof dependency {n}"
  for n in #[``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8,
      ``KahlerRigidity.Liu.ParallelComplexStructure.maximal_volume_growth,
      ``KahlerRigidity.Liu.ParallelComplexStructure.uniform_volume_lower,
      ``KahlerRigidity.Liu.ParallelComplexStructure.holomorphic_sampling,
      ``KahlerRigidity.Liu.ParallelComplexStructure.volume_growth_via_measured_limits] do
    if full.contains n then throwError "Unexpected dependency {n}"
  logInfo m!"Verified {required.size} required proof references among {bodies.toList.length} local declarations."
  logInfo "Excluded the fixed-ball proof and the earlier measured-limit conclusion."

#print axioms CheegerColding.ricci_measured_compactness
#print axioms CheegerColding.BlowDown.compactness_at_infinity
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.collapsed_measured_limit
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.collapsed_holomorphic_limit
#print axioms KahlerRigidity.CheegerColding.HolomorphicLimitFamily.square_limit
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8_via_compactness
