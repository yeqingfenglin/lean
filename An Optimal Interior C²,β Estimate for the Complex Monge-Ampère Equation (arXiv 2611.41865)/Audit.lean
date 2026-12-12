import InteriorCMA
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
    if (`InteriorCMA).isPrefixOf m then
      modules := modules + 1
      for c in data.constants do
        declarations := declarations + 1
        let axioms ← liftCoreM <| Lean.collectAxioms c.name
        for ax in axioms do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{c.name} in {m} uses unexpected axiom {ax}"
  unless modules == 27 do
    throwError "Expected 27 project modules, found {modules}"
  logInfo m!"Checked {declarations} declarations across {modules} project modules."

audit_result InteriorCMA.trace_comparison
audit_result InteriorCMA.mixed_trace_det
audit_result InteriorCMA.StrictComparison.to_lower
audit_result InteriorCMA.GreenLaws.scales
audit_result InteriorCMA.RootBound.of_holder
audit_result InteriorCMA.green_taylor_upper
audit_result InteriorCMA.sphere_taylor_upper
audit_result InteriorCMA.holder_interior
audit_result InteriorCMA.quadratic_interior
audit_result InteriorCMA.holder_green_error
audit_result InteriorCMA.quadratic_green_error
audit_result InteriorCMA.interpolated_gradient
audit_result InteriorCMA.gradient_gain
audit_result InteriorCMA.error_zoom
audit_result InteriorCMA.iterate_gradient
audit_result InteriorCMA.reach_high_exponent
audit_result InteriorCMA.green_real_smoothing
audit_result InteriorCMA.holder_iteration
audit_result InteriorCMA.quadratic_unit_ball
audit_result InteriorCMA.holder_unit_ball
audit_result InteriorCMA.RootMeanData.toBall
audit_result InteriorCMA.ball_quadratic_average
audit_result InteriorCMA.tendsto_green_second_complex
audit_result InteriorCMA.integral_green_quotient_symm
audit_result InteriorCMA.green_quotient_distribution
audit_result InteriorCMA.interior_laplacian
audit_result InteriorCMA.psh_interior_laplacian
audit_result InteriorCMA.cofactor_lower
audit_result InteriorCMA.GreenLaws.cofactor
audit_result InteriorCMA.Annuli.annular_estimate
audit_result InteriorCMA.Annuli.dyadic_summable
audit_result InteriorCMA.Annuli.newton_kernel
audit_result InteriorCMA.Annuli.potential_hessian
audit_result InteriorCMA.Annuli.hessian_cutoffs
audit_result InteriorCMA.Annuli.hessian_principal_value
audit_result InteriorCMA.Annuli.uniform_newton
audit_result InteriorCMA.Annuli.uniform_principal_value
