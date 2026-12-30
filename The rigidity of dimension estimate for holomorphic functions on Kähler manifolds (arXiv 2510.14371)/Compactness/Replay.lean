import Lean.CoreM
import Lean.Replay

/-!
# Kernel replay of the full local import graph

Load only external dependencies into the starting environment. The local
theorems, including any private lemmas, are checked by replaying the
declarations collected from the transitive imports of the entry point.
-/

open Lean

private def projectModule (m : Name) : Bool :=
  (`CheegerColding).isPrefixOf m || (`Applications).isPrefixOf m ||
    (`KahlerRigidity).isPrefixOf m || m == `RigidityCompactness

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut imports : Array Import := #[]
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut seen : NameSet := {}
  let mut todo := #[`RigidityCompactness]
  let mut repeated : Nat := 0
  let mut compiled : Array Name := #[]
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let path ← findOLean name
    let parts ← readModuleDataParts #[path]
    let some (mod, _) := parts[0]? | throw <| IO.userError s!"Missing module data in {path}"
    for dep in mod.imports do
      if projectModule dep.module then todo := todo.push dep.module
      else unless imports.any (·.module == dep.module) do imports := imports.push dep
    for ci in mod.constants do
      -- Lean emits a separate executable recursion helper for some
      -- definitions. Replay the corresponding safe definition instead.
      if !ci.isAxiom && (ci.isPartial || ci.isUnsafe) && ci.name.getString! == "_unsafe_rec" then
        compiled := compiled.push ci.name
        continue
      if ci.isUnsafe || ci.isPartial || ci.isAxiom then
        throw <| IO.userError s!"Unexpected declaration {ci.name} in {name}"
      if let some previous := constants[ci.name]? then
        -- Independent modules can generate identical equation lemmas.
        let .thmInfo a := previous | throw <| IO.userError s!"Duplicate {ci.name}"
        let .thmInfo b := ci | throw <| IO.userError s!"Duplicate {ci.name}"
        unless a.type == b.type && a.levelParams == b.levelParams &&
            a.value == b.value && a.all == b.all do
          throw <| IO.userError s!"Distinct versions of {ci.name} in {name}"
        repeated := repeated + 1
      else
        constants := constants.insert ci.name ci
  let count := seen.toList.length
  unless count == 1166 do throw <| IO.userError s!"Unexpected number of modules {count}"
  for n in compiled do
    unless constants.contains n.getPrefix do
      throw <| IO.userError s!"No logical definition for {n}"
  let start ← importModules imports {}
  for m in start.header.moduleNames do
    if projectModule m then throw <| IO.userError s!"Unexpected local import {m}"
  -- Imported libraries may have generated the same congruence theorem.
  -- Replay the local proof under a fresh name, so a pre-existing
  -- declaration cannot cause Lean.Replay to skip checking that proof.
  let mut replaySet := constants
  let mut fresh : Array (Name × Name) := #[]
  for (name, ci) in constants do
    if let some existing := start.toKernelEnv.find? name then
      let .thmInfo a := ci | throw <| IO.userError s!"Already loaded {name}"
      let .thmInfo b := existing | throw <| IO.userError s!"Unexpected collision {name}"
      unless a.type == b.type && a.levelParams == b.levelParams && a.all == b.all do
        throw <| IO.userError s!"Theorem mismatch at {name}"
      let alt := Name.str name "_rigidityReplay"
      if (start.toKernelEnv.find? alt).isSome || replaySet.contains alt then
        throw <| IO.userError s!"Replay name collision {alt}"
      replaySet := (replaySet.erase name).insert alt (.thmInfo { a with name := alt, all := [alt] })
      fresh := fresh.push (name, alt)
  let target := (← start.replay replaySet).toKernelEnv
  for (name, alt) in fresh do
    let some copy := target.find? alt | throw <| IO.userError s!"Missing replay of {name}"
    unless copy.type == constants[name]!.type do throw <| IO.userError s!"Bad replay of {name}"
  IO.println s!"Independently replayed {fresh.size} theorems also present in the external environment."
  for (name, ci) in constants do
    let some result := target.find? name | throw <| IO.userError s!"Missing declaration {name}"
    unless result.type == ci.type do throw <| IO.userError s!"Type mismatch for {name}"
  IO.println s!"Replayed {constants.size} distinct declarations in {count} modules."
  IO.println s!"Checked {repeated} identical theorem copies and excluded {compiled.size} executable recursion helpers."
