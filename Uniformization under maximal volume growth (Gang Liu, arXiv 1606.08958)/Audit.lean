import LiuUniformization
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Audit every local declaration, including private and generated ones.
The printed signatures below are part of the record of remaining premises. -/

open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut base : Nat := 0
  let mut baseDecls : Nat := 0
  let mut added : Nat := 0
  let mut newDecls : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`KahlerRigidity).isPrefixOf m || (`LiuUniformization).isPrefixOf m then
      if (`KahlerRigidity).isPrefixOf m then
        base := base + 1
        baseDecls := baseDecls + data.constants.size
      else
        added := added + 1
        newDecls := newDecls + data.constants.size
      for c in data.constants do
        for ax in (← liftCoreM <| Lean.collectAxioms c.name) do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{m} declaration {c.name} depends on {ax}"
  unless base == 154 && added == 26 do
    throwError "Unexpected import counts {base} and {added}"
  logInfo m!"KahlerRigidity: {baseDecls} declarations in {base} modules."
  logInfo m!"LiuUniformization: {newDecls} declarations in {added} modules."
  logInfo m!"Audited {baseDecls + newDecls} declarations in {base + added} modules including the rigidity dependency."
  logInfo "Allowed axioms: propext, Classical.choice, Quot.sound."

open KahlerRigidity KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure
open LiuUniformization

#print LiuTheorem11
#print PolynomialChart
#check theorem_1_1_of_radial_limit
#check chart_of_tangent_action
#check quotient_degree
#check theorem_1_9_of_liu
#print axioms MaximalVolumeGrowth.noncompact
#print axioms asymptotic_volume_ratio
#print axioms maximalVolumeGrowth_iff_positive_limit
#print axioms nonconstant_degree_ge_one
#print axioms finite_growthDegrees
#print axioms exists_degree_layer
#print axioms uniform_doubling_lower
#print axioms maxModulus_product_lower
#print axioms growth_degree_mul
#print axioms growth_of_holomorphic_quotient
#print axioms quotient_degree
#print axioms exponent_of_local_doubling
#print axioms exponent_of_leibniz_limit
#print axioms finite_tangency_space_bound
#print axioms affine_coefficient_limit
#print axioms spectral_of_rows
#print axioms exists_adapted_basis
#print axioms exists_stable_complement
#print axioms exists_derivation_of_tangent
#print axioms semisimple_invariance
#print axioms derivation_invariance
#print axioms global_chart_of_contraction
#print axioms chart_of_diagonal_invariance
#print axioms chart_of_polynomial_orbits
#print axioms chart_of_derivation
#print axioms chart_of_tangent_action
#print axioms chart_of_limit_action
#print axioms finite_uniformization_test
#print axioms block_limit
#print axioms chart_of_radial_limit
#print axioms theorem_1_1_of_radial_limit
#print axioms polynomial_chart_linear
#print axioms theorem_1_8
#print axioms theorem_1_9_of_liu

