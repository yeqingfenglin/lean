import Lean.CoreM
import Lean.Replay

/-!
# Replay both project libraries with the Lean kernel

Only external dependencies are imported in the initial environment.
The source directories contain ordinary single-part Lean modules.
-/

open Lean

private def projectModule (m : Name) : Bool :=
  (`PDEWeak).isPrefixOf m || (`InteriorCMA).isPrefixOf m || m == `InteriorRough

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut imports : Array Import := #[]
  let mut constants : Std.HashMap Name ConstantInfo := {}
  -- Lean generates the same unfolding and simp-congruence theorems in
  -- several independent modules. Only identical copies are allowed.
  let shared : Array Name := #[`InteriorCMA.Poisson.piece.congr_simp,
    `InteriorCMA.green.eq_1, `InteriorCMA.green.congr_simp,
    `InteriorCMA.root.eq_1,
    `PDEWeak.Campanato.scale.eq_1,
    `PDEWeak.RoughModel.profile.eq_1,
    `PDEWeak.RoughModel.solution.eq_1,
    `PDEWeak.RoughModel.value.eq_1,
    `PDEWeak.RoughModel.density.eq_1,
    `PDEWeak.RoughModel.radial.eq_1,
    `InteriorCMA.Poisson.conv.eq_1,
    `InteriorCMA.Annuli.potential.eq_1,
    `InteriorCMA.Poisson.approx.eq_1,
    `InteriorCMA.Poisson.shrink.eq_1,
    `InteriorCMA.Poisson.conv.congr_simp]
  let mut repeated := 0
  let mut names := #[`InteriorCMA, `InteriorRough]
  for root in #[`InteriorCMA, `PDEWeak] do
    for entry in ← System.FilePath.readDir root.toString do
      if entry.path.extension == some "lean" then
        names := names.push (Name.str root entry.path.fileStem.get!)
  unless names.size == 311 do
    throw <| IO.userError s!"Unexpected source count {names.size}"
  for name in names do
    let path ← findOLean name
    let parts ← readModuleDataParts #[path]
    let some (mod, _) := parts[0]? | throw <| IO.userError s!"Missing module data in {path}"
    for dep in mod.imports do
      unless projectModule dep.module || imports.any (·.module == dep.module) do
        imports := imports.push dep
    for ci in mod.constants do
      if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Cannot replay {ci.name}"
      if ci.isAxiom then throw <| IO.userError s!"Local axiom {ci.name}"
      if let some previous := constants[ci.name]? then
        unless shared.contains ci.name do throw <| IO.userError s!"Duplicate {ci.name}"
        let .thmInfo a := previous | throw <| IO.userError s!"Unexpected kind of {ci.name}"
        let .thmInfo b := ci | throw <| IO.userError s!"Unexpected kind of {ci.name}"
        unless a.type == b.type && a.levelParams == b.levelParams &&
            a.value == b.value && a.all == b.all do
          throw <| IO.userError s!"Distinct versions of {ci.name}"
        repeated := repeated + 1
      else
        constants := constants.insert ci.name ci
  let start ← importModules imports {}
  for m in start.header.moduleNames do
    if projectModule m then throw <| IO.userError s!"Unexpected local import {m}"
  for (name, _) in constants do
    if (start.toKernelEnv.find? name).isSome then throw <| IO.userError s!"Already loaded {name}"
  let target := (← start.replay constants).toKernelEnv
  -- Replayed constants live in the kernel environment, outside the elaborator's
  -- asynchronous declaration table.
  for (name, ci) in constants do
    let some result := target.find? name | throw <| IO.userError s!"Missing declaration {name}"
    unless result.type == ci.type do throw <| IO.userError s!"Type mismatch for {name}"
  IO.println s!"Kernel replay passed for {constants.size} distinct declarations across {names.size} project modules."
  IO.println s!"Checked {constants.size + repeated} declaration entries including {repeated} identical generated copies."
