import CriticalMT
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! A build failure here means that a target used an unexpected axiom. -/

open Lean Elab Command

elab "audit_mt " n:ident : command => do
  let name ← liftCoreM <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo n
  let axioms ← Lean.collectAxioms name
  for ax in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "{name} uses unexpected axiom {ax}"
  logInfo m!"{name} verified with {axioms}"

audit_mt CriticalMT.critical_moser_trudinger
audit_mt CriticalMT.critical_domain
audit_mt CriticalMT.critical_ball
audit_mt CriticalMT.critical_disc
audit_mt CriticalMT.volume_capacity
audit_mt CriticalMT.ballCapacity_lt_top
audit_mt CriticalMT.sublevel_volume
audit_mt CriticalMT.paper_sharp
audit_mt CriticalMT.paper_sharp_euclidean
audit_mt CriticalMT.paper_power_sharp
audit_mt CriticalMT.supercritical_unbounded_of_pos
audit_mt CriticalMT.energy_increment
audit_mt CriticalMT.endpoint_of_twoLevels

#check CriticalMT.critical_moser_trudinger
#check CriticalMT.paper_sharp

