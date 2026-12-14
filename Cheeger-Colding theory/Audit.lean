import CheegerColding
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Transitive axiom audit of every local declaration, including private ones. -/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`CheegerColding).isPrefixOf m then
      modules := modules + 1
      decls := decls + data.constants.size
      for c in data.constants do
        for ax in (← liftCoreM <| Lean.collectAxioms c.name) do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{m} declaration {c.name} depends on {ax}"
  unless modules == 68 do
    throwError "Unexpected module count {modules}"
  logInfo m!"Checked {decls} declarations across {modules} local modules."
  logInfo "Allowed axioms are propext, Classical.choice and Quot.sound."

open CheegerColding

#print axioms distance_support
#print axioms abresch_gromoll
#print axioms small_excess
#print axioms PointedLimit.abresch_gromoll
#print axioms HasExcessComparison.first_order
#print axioms PointedLimit.iff_ballCorrespondence_of_sources
#print axioms PointedLimit.ricci_ghDist_tendsto
#print axioms PointedLimit.opposite_busemann
#print axioms PointedLimit.line_through
#print axioms PointedLimit.ricci_line_poles
#print axioms measureContraction_of_ricci
#print axioms ae_unique_segment
#print axioms ae_segmentIntegral_eq
#print axioms segment_inequality
#print axioms exists_good_segment_family
#print axioms poincare_pair_power
#print axioms harmonic_height_estimate_approx
#print axioms ricci_compactness
#print axioms PointedLimit.line_of_distant_poles
#print axioms PointedLimit.exists_tangent
#print axioms TangentAt.line_of_between
#print axioms harmonic_gradient_estimate
#print axioms exists_test_poincare
#print axioms exists_harmonic_smooth_data
#print axioms exists_harmonic_approx
#print axioms RicciModel.exists_harmonic_height
#print axioms PointedLimit.harmonic_busemann
#print axioms almost_splitting_of_limit_splitting
#print axioms uniform_harmonic_approximation
#print axioms local_harmonic_hessian_estimate
#print axioms product_ghDist_le
#print axioms PointedLimit.splitting_of_distance_estimate

#check segment_inequality
#check poincare_pair_power
#check PointedLimit.line_through
#check PointedLimit.splitting_of_distance_estimate

#check ricci_compactness
#check PointedLimit.exists_tangent
#check PointedLimit.harmonic_busemann
#check almost_splitting_of_limit_splitting
