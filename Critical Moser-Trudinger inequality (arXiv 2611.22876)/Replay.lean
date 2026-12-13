import Lean.CoreM
import Lean.Replay

/-!
# Kernel replay of the three local libraries

Use Lean's kernel replay API on the local declarations as one batch. Only the
external imports are loaded into the starting environment. These local
proof files use ordinary single-part Lean modules.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut imports : Array Import := #[]
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut modules := 0
  let mut repeated := 0
  let mut names : Array Name := #[`CriticalMT]
  for (dir, modPrefix) in [("CriticalMT", `CriticalMT), ("PDEWeak", `PDEWeak),
      ("PaperAudit", Name.anonymous)] do
    for entry in ← System.FilePath.readDir dir do
      if entry.path.extension == some "lean" then
        names := names.push <| Name.str modPrefix entry.path.fileStem.get!
  unless names.size == 201 do throw <| IO.userError s!"Expected 201 modules, found {names.size}"
  for name in names do
    let path ← findOLean name
    let parts ← readModuleDataParts #[path]
    let some (mod, _) := parts[0]? | throw <| IO.userError s!"Missing module data in {path}"
    for dep in mod.imports do
      unless names.contains dep.module || imports.any (·.module == dep.module) do
        imports := imports.push dep
    for ci in mod.constants do
      if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Cannot replay {ci.name}"
      if ci.isAxiom then throw <| IO.userError s!"Local axiom {ci.name}"
      -- Independent modules can generate the very same equation lemma.
      -- Require equality of the complete theorem values, including proofs.
      if let some prev := constants[ci.name]? then
        match prev, ci with
        | .thmInfo a, .thmInfo b =>
          unless a == b do throw <| IO.userError s!"Conflicting theorem {ci.name}"
          repeated := repeated + 1
          continue
        | _, _ => throw <| IO.userError s!"Duplicate {ci.name}"
      constants := constants.insert ci.name ci
    modules := modules + 1
  let start ← importModules imports {}
  for m in start.header.moduleNames do
    if names.contains m then throw <| IO.userError s!"Unexpected local import {m}"
  -- An external module can independently generate a simp congruence lemma.
  -- Give its local proof a fresh name so the kernel checks the body again.
  let mut batch := constants
  let mut overlaps := 0
  for (name, ci) in constants do
    if let some old := start.toKernelEnv.find? name then
      match old, ci with
      | .thmInfo a, .thmInfo b =>
        unless a.type == b.type && a.levelParams == b.levelParams && a.all == b.all do
          throw <| IO.userError s!"Conflicting imported theorem {name}"
        let fresh := `ReplayLocal ++ name
        if batch.contains fresh || (start.toKernelEnv.find? fresh).isSome then
          throw <| IO.userError s!"Name collision {fresh}"
        batch := (batch.erase name).insert fresh (.thmInfo { b with name := fresh, all := [fresh] })
        overlaps := overlaps + 1
      | _, _ => throw <| IO.userError s!"Already loaded {name}"
  let target := (← start.replay batch).toKernelEnv
  -- Replayed constants live in the kernel environment, outside the elaborator's
  -- asynchronous declaration table.
  for (name, ci) in batch do
    let some result := target.find? name | throw <| IO.userError s!"Missing declaration {name}"
    unless result.type == ci.type do throw <| IO.userError s!"Type mismatch for {name}"
  IO.println s!"Kernel replay passed for {constants.size} distinct declarations across {modules} local library modules."
  IO.println s!"Identical repeated theorem declarations: {repeated}."
  IO.println s!"Proofs also present in external imports and rechecked under fresh names: {overlaps}."
