import KahlerRigidity
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Audit the entire local graph. Dependencies of each declaration are traced transitively. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  let mut geo : Nat := 0
  let mut geoDecls : Nat := 0
  let mut localDecls : Std.HashMap Name ConstantInfo := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`KahlerRigidity).isPrefixOf m then
      modules := modules + 1
      decls := decls + data.constants.size
      if (`KahlerRigidity.CheegerColding).isPrefixOf m then
        geo := geo + 1
        geoDecls := geoDecls + data.constants.size
      for c in data.constants do
        localDecls := localDecls.insert c.name c
        if c.isAxiom || ((c.isUnsafe || c.isPartial) && c.name.getString! != "_unsafe_rec") then
          throwError "Unexpected local declaration {c.name} in {m}"
        for ax in (← liftCoreM <| Lean.collectAxioms c.name) do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{m} declaration {c.name} depends on {ax}"
  unless modules == 665 && geo == 93 do
    throwError "Unexpected import counts {modules} and {geo}"
  logInfo m!"Checked {decls} declarations across {modules} local modules."
  logInfo m!"KahlerRigidity.CheegerColding contains {geoDecls} declarations across {geo} modules."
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
  let mut helpers : Nat := 0
  for (n,c) in localDecls do
    if c.isUnsafe || c.isPartial then
      let some original := localDecls[n.getPrefix]? | throwError "Missing logical definition of {n}"
      if original.isUnsafe || original.isPartial || original.isAxiom then
        throwError "Unexpected logical definition of {n}"
      helpers := helpers + 1
  logInfo m!"Found {localDecls.size} distinct names, including {helpers} executable recursion helpers."
  let proof ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_5 true
  let required := #[
    ``KahlerRigidity.Liu.ParallelComplexStructure.flat_of_maximal_dimension,
    ``KahlerRigidity.Liu.ParallelComplexStructure.curvature_zero_of_maximal,
    ``KahlerRigidity.Liu.ParallelComplexStructure.prescribed_extremal,
    ``KahlerRigidity.Liu.ParallelComplexStructure.peaking_power,
    ``KahlerRigidity.Liu.ParallelComplexStructure.leading_bound,
    ``KahlerRigidity.Liu.ParallelComplexStructure.null_tangent_of_power_bound,
    ``KahlerRigidity.Liu.ParallelComplexStructure.curvatureTensor_zero_of_holomorphic_sectional_zero,
    ``KahlerRigidity.Liu.ParallelComplexStructure.flat_holomorphic_exponential,
    ``KahlerRigidity.Liu.ParallelComplexStructure.flat_of_holomorphic_exponential,
    ``KahlerRigidity.Liu.ParallelComplexStructure.linear_growth_isometry,
    ``KahlerRigidity.radial_descent,
    ``KahlerRigidity.FlatAt.dimension]
  for n in required do
    unless proof.contains n do throwError "Missing equality proof step {n}"
  let first ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_6 true
  let firstSteps := #[
    ``KahlerRigidity.Liu.ParallelComplexStructure.curvature_zero_of_threshold,
    ``KahlerRigidity.Liu.ParallelComplexStructure.contact_radius,
    ``KahlerRigidity.Liu.ParallelComplexStructure.ContactSet.vanish,
    ``KahlerRigidity.Liu.ParallelComplexStructure.ContactSet.weighted_max,
    ``KahlerRigidity.Liu.ParallelComplexStructure.ContactSet.compact_values,
    ``KahlerRigidity.Liu.ParallelComplexStructure.unit_vector_subseq,
    ``KahlerRigidity.Liu.ParallelComplexStructure.LogContact.curvature_test,
    ``KahlerRigidity.Liu.ParallelComplexStructure.radial_ddR,
    ``KahlerRigidity.Liu.ParallelComplexStructure.contact_bianchi,
    ``KahlerRigidity.Liu.ParallelComplexStructure.contact_bianchi_identity,
    ``KahlerRigidity.Liu.ParallelComplexStructure.ddR_nonneg,
    ``KahlerRigidity.Liu.ParallelComplexStructure.bisec_second,
    ``KahlerRigidity.Liu.ParallelComplexStructure.LogContact.gradient_eq,
    ``KahlerRigidity.Liu.ParallelComplexStructure.weighted_gradient_trace,
    ``KahlerRigidity.Liu.ParallelComplexStructure.LogContact.max,
    ``KahlerRigidity.Liu.ParallelComplexStructure.radial_contact,
    ``KahlerRigidity.Liu.ParallelComplexStructure.curvature_zero_of_contact,
    ``KahlerRigidity.Liu.ParallelComplexStructure.contact_kernel_full,
    ``KahlerRigidity.Liu.ParallelComplexStructure.contact_tangent_of_power_bound,
    ``KahlerRigidity.Liu.ParallelComplexStructure.extremal_avoiding_subspace,
    ``KahlerRigidity.Liu.ParallelComplexStructure.real_dimension_of_threshold,
    ``KahlerRigidity.Liu.ParallelComplexStructure.flat_at_of_zero_curvature_third,
    ``KahlerRigidity.Liu.ParallelComplexStructure.FlatParametrization.injective]
  for n in firstSteps do
    unless first.contains n do throwError "Missing first rigidity proof step {n}"
  for root in #[``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_5,
      ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_6,
      ``KahlerRigidity.Liu.ParallelComplexStructure.dimension_gap,
      ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_6_curve,
      ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_6_linear] do
    let full ← walk root false
    for n in #[``KahlerRigidity.KahlerFactor.SplittingThrough,
        ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_6_of_splitting,
        ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_9_of_uniformization] do
      if full.contains n then throwError "Unexpected dependency {n} in {root}"
  logInfo m!"Verified {required.size} proof references for Theorem 1.5."
  logInfo m!"Verified {firstSteps.size} proof references for Theorem 1.6."
  logInfo "Excluded the conditional splitting and uniformization routes from equality and the first rigidity gap."
  let fiber ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.high_growth_finite_fibers true
  let fiberSteps := #[
    ``KahlerRigidity.Liu.ParallelComplexStructure.high_growth_field,
    ``KahlerRigidity.Liu.ParallelComplexStructure.high_growth_interpolates,
    ``KahlerRigidity.Liu.ParallelComplexStructure.regular_sheet_interpolation,
    ``KahlerRigidity.Liu.ParallelComplexStructure.holomorphic_weighted_approximation,
    ``KahlerRigidity.Liu.ParallelComplexStructure.holomorphic_of_smooth_and_linear,
    ``KahlerRigidity.Liu.ParallelComplexStructure.holomorphic_mean_bound,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.sheet_data,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.interpolate_sheet,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.exact_interpolation,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.smooth_weighted_approximation,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.smooth_representative,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.weak_weighted_approximation,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.pairing_estimate_inner,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.represent_tests,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.annihilator_approximation,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.local_energy,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.in_energy_of_test_bound,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.in_energy_of_resolvent_bound,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.weak_harmonic,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.joint_representative,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.smooth_harmonic_representative,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.interior_harmonic_representative,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.localized_divergence,
    ``KahlerRigidity.CheegerColding.GrowthFieldGenerators.finite_fibers_of_interpolate_sheet]
  for n in fiberSteps do
    unless fiber.contains n do throwError "Missing finite holomorphic projection proof step {n}"
  logInfo m!"Verified {fiberSteps.size} proof references for finite holomorphic projection."
  let curves ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_9_curve true
  let curvesSteps := #[
    ``KahlerRigidity.Liu.ParallelComplexStructure.curve_uniformization,
    ``KahlerRigidity.Liu.ParallelComplexStructure.curve_uniformization_simply_connected,
    ``KahlerRigidity.Liu.ParallelComplexStructure.curve_uniformization_of_singleton,
    ``KahlerRigidity.Liu.ParallelComplexStructure.curve_lift_bound,
    ``KahlerRigidity.Liu.ParallelComplexStructure.curve_surjective]
  for n in curvesSteps do
    unless curves.contains n do throwError "Missing curve uniformization proof step {n}"
  logInfo m!"Verified {curvesSteps.size} proof references for curve uniformization."
  let envelope ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.high_growth_envelope true
  let envelopeSteps := #[
    ``KahlerRigidity.Liu.ParallelComplexStructure.high_growth_density,
    ``KahlerRigidity.Liu.ParallelComplexStructure.exists_strict_envelope,
    ``KahlerRigidity.Liu.ParallelComplexStructure.Jacobian.jacSq_growth,
    ``KahlerRigidity.Liu.ParallelComplexStructure.Jacobian.jacSq_plane,
    ``KahlerRigidity.Liu.ParallelComplexStructure.Jacobian.density_strict,
    ``KahlerRigidity.Liu.ParallelComplexStructure.Jacobian.plane_frame,
    ``KahlerRigidity.Liu.ParallelComplexStructure.Jacobian.hessian_logGram,
    ``KahlerRigidity.Liu.ParallelComplexStructure.Jacobian.curvatureMap_trace,
    ``KahlerRigidity.Liu.ParallelComplexStructure.Jacobian.trace_derivative,
    ``KahlerRigidity.Liu.ParallelComplexStructure.Jacobian.det_derivative,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.dense_nondegenerate,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.weight_strict]
  for n in envelopeSteps do
    unless envelope.contains n do throwError "Missing the strictly plurisubharmonic envelope proof step {n}"
  logInfo m!"Verified {envelopeSteps.size} proof references for the strictly plurisubharmonic envelope."
  let strictPsh ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.high_growth_strict_weight true
  let strictPshSteps := #[
    ``KahlerRigidity.Liu.ParallelComplexStructure.high_growth_envelope,
    ``KahlerRigidity.Liu.ParallelComplexStructure.realInverseCharts,
    ``KahlerRigidity.Liu.ParallelComplexStructure.localSmoothable_of_strictViscosity,
    ``KahlerRigidity.Liu.ParallelComplexStructure.LocalPSH.smooth_on_ball,
    ``KahlerRigidity.Liu.ParallelComplexStructure.LocalPSH.StrictOn.submean,
    ``KahlerRigidity.Richberg.smooth_strict,
    ``KahlerRigidity.Richberg.Patches.smooth,
    ``KahlerRigidity.Richberg.Patches.strict,
    ``KahlerRigidity.Richberg.level_smooth_branch,
    ``KahlerRigidity.Richberg.level_support,
    ``KahlerRigidity.Richberg.compact_planeTrace_bound,
    ``KahlerRigidity.Richberg.make_branch]
  for n in strictPshSteps do
    unless strictPsh.contains n do throwError "Missing the smooth strictly plurisubharmonic weight proof step {n}"
  logInfo m!"Verified {strictPshSteps.size} proof references for the smooth strictly plurisubharmonic weight."
  let jetProof ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.high_growth_on_compact true
  let jetProofSteps := #[
    ``KahlerRigidity.Liu.ParallelComplexStructure.high_growth_coordinates_at,
    ``KahlerRigidity.Liu.ParallelComplexStructure.high_growth_separates,
    ``KahlerRigidity.Liu.ParallelComplexStructure.jet_control_of_threshold,
    ``KahlerRigidity.Liu.ParallelComplexStructure.interpolation_of_control,
    ``KahlerRigidity.Liu.ParallelComplexStructure.jets_of_control,
    ``KahlerRigidity.Liu.ParallelComplexStructure.high_growth_strict_weight,
    ``KahlerRigidity.Liu.ParallelComplexStructure.jet_tendsto_of_lower,
    ``KahlerRigidity.Liu.ParallelComplexStructure.complex_weighted_approximation,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.complex_jet_limit,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.jet_bound,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.jet_interpolate,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.simultaneous_poles,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.weak_weighted_complex,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.pairing_estimate_complex,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.weak_weighted_of_pairing,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.smooth_representative,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.uniform_complex_bound,
    ``KahlerRigidity.Liu.ParallelComplexStructure.exists_global_pole]
  for n in jetProofSteps do
    unless jetProof.contains n do throwError "Missing first jet interpolation proof step {n}"
  logInfo m!"Verified {jetProofSteps.size} proof references for first jet interpolation."
  let paperSplit ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_6_by_splitting true
  let paperSplitSteps := #[
    ``KahlerRigidity.KahlerFactor.theorem_2_5,
    ``KahlerRigidity.KahlerFactor.split_of_extremal,
    ``KahlerRigidity.KahlerFactor.linear_of_extremal,
    ``KahlerRigidity.ExtremalSplit.exists_log_density,
    ``KahlerRigidity.ExtremalSplit.HeatDensity.matrix,
    ``KahlerRigidity.ExtremalSplit.Potential.parallel_top_jet,
    ``KahlerRigidity.ExtremalSplit.parallel_of_sharp,
    ``KahlerRigidity.ExtremalSplit.linear_of_parallel,
    ``KahlerRigidity.KahlerFactor.split_of_linear,
    ``KahlerRigidity.KahlerFactor.Decomposition.residual_extremal,
    ``KahlerRigidity.KahlerFactor.Decomposition.theorem_3_1,
    ``KahlerRigidity.KahlerFactor.corollary_3_2,
    ``KahlerRigidity.Liu.ParallelComplexStructure.exists_universal_cover,
    ``KahlerRigidity.KahlerLift.dimension_le,
    ``KahlerRigidity.KahlerLift.flat_cover]
  for n in paperSplitSteps do
    unless paperSplit.contains n do throwError "Missing the Section 3 splitting argument proof step {n}"
  logInfo m!"Verified {paperSplitSteps.size} proof references for the Section 3 splitting argument."

  let ballSolve ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.ball_weighted_estimate true
  let ballSolveSteps := #[
    ``KahlerRigidity.Liu.ParallelComplexStructure.local_weighted_estimate,
    ``KahlerRigidity.Liu.ParallelComplexStructure.ball_defining_function,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.sublevel_solution,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.domain_solution,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.domain_solution_of_pairing,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.domain_pairing,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.pairing_cost,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.boundary_weight_levi,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.boundary_log,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.DomainSolution.smooth_interior,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.DomainSolution.closed,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.DomainSolution.components,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.interior_harmonic_representative]
  for n in ballSolveSteps do
    unless ballSolve.contains n do throwError "Missing local weighted approximation proof step {n}"
  logInfo m!"Verified {ballSolveSteps.size} proof references for local weighted approximation."

  let deckRoute ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_6_paper true
  let deckRouteSteps := #[
    ``KahlerRigidity.KahlerFactor.theorem_2_5,
    ``KahlerRigidity.KahlerFactor.Decomposition.theorem_3_1,
    ``KahlerRigidity.KahlerFactor.corollary_3_2,
    ``KahlerRigidity.KahlerLift.theorem_3_3_by_translation,
    ``KahlerRigidity.KahlerLift.flat_projection_injective,
    ``KahlerRigidity.PaperDeck.isometry_fixed_point,
    ``KahlerRigidity.PaperDeck.unitary_coordinates,
    ``KahlerRigidity.PaperDeck.split_translation,
    ``KahlerRigidity.PaperDeck.translation_component_zero,
    ``KahlerRigidity.lemma_3_4,
    ``KahlerRigidity.PaperDeck.translation_invariant,
    ``KahlerRigidity.PaperDeck.diagonal_translation,
    ``KahlerRigidity.PaperDeck.coefficient_claim,
    ``KahlerRigidity.PaperDeck.leading_comparison]
  for n in deckRouteSteps do
    unless deckRoute.contains n do throwError "Missing the translation argument in Section 3 proof step {n}"
  logInfo m!"Verified {deckRouteSteps.size} proof references for the translation argument in Section 3."

  let sectional ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_6_2 true
  let sectionalSteps := #[
    ``KahlerRigidity.Liu.ParallelComplexStructure.curvature_zero_of_maximal_sectional,
    ``KahlerRigidity.Liu.ParallelComplexStructure.unit_null_of_maximal_sectional,
    ``KahlerRigidity.Liu.ParallelComplexStructure.null_tangent_of_power_bound_of_sectional,
    ``KahlerRigidity.Liu.jet_surjective_of_threeCircle,
    ``KahlerRigidity.Liu.power_bound_of_prescribed_term]
  for n in sectionalSteps do
    unless sectional.contains n do throwError "Missing the sectional curvature theorem proof step {n}"
  logInfo m!"Verified {sectionalSteps.size} proof references for the sectional curvature theorem."

  let vectorForm ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight.weak_holomorphic true
  let vectorFormSteps := #[
    ``KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight.cutoff_test_bound,
    ``KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight.approximable_near,
    ``KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight.local_energy_decomposition,
    ``KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight.scalar_approximable,
    ``KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight.localized_dirPair,
    ``KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight.energy_localize]
  for n in vectorFormSteps do
    unless vectorForm.contains n do throwError "Missing holomorphicity of weak tangent fields proof step {n}"
  logInfo m!"Verified {vectorFormSteps.size} proof references for holomorphicity of weak tangent fields."

  let derivation ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.uniformization_of_local_euler true
  let derivationSteps := #[
    ``KahlerRigidity.Liu.ParallelComplexStructure.uniformization_of_control_euler,
    ``KahlerRigidity.Liu.ParallelComplexStructure.jet_control_of_threshold,
    ``KahlerRigidity.Liu.ParallelComplexStructure.euler_of_local,
    ``KahlerRigidity.UniformEuler.positive_truncation,
    ``KahlerRigidity.UniformEuler.preserving_of_finite,
    ``KahlerRigidity.UniformEuler.stable_sequence,
    ``KahlerRigidity.UniformEuler.stabilizes,
    ``KahlerRigidity.UniformEuler.glue,
    ``KahlerRigidity.Liu.GrowthApproximation.growth_splitting,
    ``KahlerRigidity.Liu.GrowthApproximation.real_projection_estimate,
    ``KahlerRigidity.Liu.ParallelComplexStructure.real_weight_family_of_control,
    ``KahlerRigidity.Liu.ParallelComplexStructure.tangent_of_control,
    ``KahlerRigidity.Liu.ParallelComplexStructure.uniformization_of_control_eigenfunctions,
    ``KahlerRigidity.Liu.ParallelComplexStructure.coordinates_of_control,
    ``KahlerRigidity.Liu.ParallelComplexStructure.separates_of_control]
  for n in derivationSteps do
    unless derivation.contains n do throwError "Missing the Euler operator and weighted contraction proof step {n}"
  logInfo m!"Verified {derivationSteps.size} proof references for the Euler operator and weighted contraction."

  let exhaust ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.strict_weight_of_proper true
  let exhaustSteps := #[
    ``KahlerRigidity.Liu.ParallelComplexStructure.weight_sublevel_compact,
    ``KahlerRigidity.Richberg.AffineBand.strictify,
    ``KahlerRigidity.Richberg.AffineBand.patches,
    ``KahlerRigidity.Richberg.AffineBand.line_gap,
    ``KahlerRigidity.Richberg.Patches.strict,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.weight_psh]
  for n in exhaustSteps do
    unless exhaust.contains n do throwError "Missing strictification of the logarithmic exhaustion proof step {n}"
  logInfo m!"Verified {exhaustSteps.size} proof references for strictification of the logarithmic exhaustion."

  let atlasDim ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.real_dimension_of_atlas true
  let atlasDimSteps := #[
    ``KahlerRigidity.ChartDimension.dimension_eq,
    ``KahlerRigidity.ChartDimension.regular_point,
    ``KahlerRigidity.ChartDimension.maximal_rank,
    ``KahlerRigidity.ChartDimension.generalized_inverse,
    ``KahlerRigidity.ChartDimension.injective_linear_part,
    ``KahlerRigidity.ChartDimension.vanishing_direction,
    ``KahlerRigidity.ChartDimension.injective_projection]
  for n in atlasDimSteps do
    unless atlasDim.contains n do throwError "Missing the real dimension calculation proof step {n}"
  logInfo m!"Verified {atlasDimSteps.size} proof references for the real dimension calculation."

  let covariant ← walk ``KahlerRigidity.KahlerFactor.theorem_2_5_covariant true
  let covariantSteps := #[
    ``KahlerRigidity.Liu.ParallelComplexStructure.covariantOrder_eq,
    ``KahlerRigidity.Liu.ParallelComplexStructure.covariantVanishing_iff,
    ``KahlerRigidity.KahlerFactor.theorem_2_5_of_equality,
    ``KahlerRigidity.KahlerFactor.theorem_2_5_of_degree_eq_order,
    ``KahlerRigidity.KahlerFactor.theorem_2_5,
    ``KahlerRigidity.KahlerFactor.split_of_extremal]
  for n in covariantSteps do
    unless covariant.contains n do throwError "Missing the covariant formulation of Theorem 2.5 proof step {n}"
  logInfo m!"Verified {covariantSteps.size} proof references for the covariant formulation of Theorem 2.5."

  for n in #[``KahlerRigidity.Liu.ParallelComplexStructure.real_dimension_of_threshold,
      ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_6,
      ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_6_of_splitting,
      ``KahlerRigidity.Liu.ParallelComplexStructure.curvature_zero_of_threshold] do
    if deckRoute.contains n then throwError "Unexpected dependency {n} in the paper proof"
  logInfo "The splitting and translation proof is independent of the contact proof."

  let realCase ← walk ``KahlerRigidity.PaperMixed.real_space_bound true
  let realCaseSteps := #[
    ``KahlerRigidity.PaperMixed.real_intersection_bound,
    ``KahlerRigidity.PaperMixed.lemma_4_4,
    ``KahlerRigidity.PaperMixed.intersection_euclidean,
    ``KahlerRigidity.PaperMixed.lemma_4_5,
    ``KahlerRigidity.PaperMixed.independent_by_coefficients,
    ``KahlerRigidity.PaperMixed.fixed_square_sum,
    ``KahlerRigidity.PaperMixed.remark_2_10,
    ``KahlerRigidity.PaperMixed.binomial_balance,
    ``KahlerRigidity.PaperMixed.intersection_inequality]
  for n in realCaseSteps do
    unless realCase.contains n do throwError "Missing the real case in Section 4.2 proof step {n}"
  logInfo m!"Verified {realCaseSteps.size} proof references for the real case in Section 4.2."

  let mixedCase ← walk ``KahlerRigidity.PaperMixed.mixed_space_bound true
  let mixedCaseSteps := #[
    ``KahlerRigidity.PaperMixed.one_real_axis_bound,
    ``KahlerRigidity.PaperMixed.mixed_intersection_bound,
    ``KahlerRigidity.PaperMixed.lemma_4_5,
    ``KahlerRigidity.PaperMixed.finrank_restriction,
    ``KahlerRigidity.PaperMixed.lemma_2_9,
    ``KahlerRigidity.PaperMixed.intersection_inequality,
    ``KahlerRigidity.PaperMixed.T_mem,
    ``KahlerRigidity.PaperMixed.binomial_balance,
    ``KahlerRigidity.euclideanSpaceO_dimension]
  for n in mixedCaseSteps do
    unless mixedCase.contains n do throwError "Missing the mixed cases in Section 4.2 proof step {n}"
  logInfo m!"Verified {mixedCaseSteps.size} proof references for the mixed cases in Section 4.2."

open KahlerRigidity KahlerRigidity.CheegerColding KahlerRigidity.Liu

#print axioms exists_radial_chart
#print axioms exponentialVolume_map
#print axioms exponentialVolume_dilation_le
#print axioms radial_transport
#print axioms measureContraction_of_ricci
#print axioms BlowDown.weakVolume_of_contraction
#print axioms ParallelComplexStructure.estimates
#print axioms distance_barrier
#print axioms BlowDown.quadratic_comparison
#print axioms quadratic_majorant
#print axioms sphere_approx
#print axioms distributional_of_quadratic
#print axioms ParallelComplexStructure.mean_stable
#print axioms ParallelComplexStructure.euclidean_dimension
#print axioms full_source_rank
#print axioms regular_perturbation
#print axioms holomorphic_image_ball
#print axioms thick_image
#print axioms complex_image_volume_lower
#print axioms limit_rank
#print axioms BlowDown.separating_family
#print axioms ParallelComplexStructure.full_limit_noncollapse
#print axioms ParallelComplexStructure.volume_growth_of_euclidean_model
#print axioms ParallelComplexStructure.volume_growth_of_line_splitting

#print axioms ParallelComplexStructure.squared_distance_support
#print axioms peak_radial_support
#print axioms ParallelComplexStructure.no_peak_contact
#print axioms no_zero_near_peak
#print axioms weighted_peak
#print axioms growth_amplification
#print axioms small_packing
#print axioms ParallelComplexStructure.holomorphic_sampling
#print axioms ParallelComplexStructure.maximal_volume_growth
#print axioms ParallelComplexStructure.collapsed_dimension
#print axioms ParallelComplexStructure.second_rigidity_of_uniformization

#print axioms ParallelComplexStructure.noncompact_of_threshold
#print axioms ParallelComplexStructure.theorem_1_8
#print axioms ParallelComplexStructure.uniform_volume_lower
#print axioms ParallelComplexStructure.euclidean_volume_lower
#print axioms ParallelComplexStructure.theorem_1_9_of_uniformization
#print axioms biholomorphic_of_proper_regular
#print axioms exists_affine_ray
#print axioms ParallelComplexStructure.linear_gradient_constant
#print axioms bijective_regular_of_rays
#print axioms ParallelComplexStructure.linear_growth_coordinates
#print axioms ParallelComplexStructure.theorem_1_9_linear

#check ParallelComplexStructure.theorem_1_8
#check ParallelComplexStructure.theorem_1_9_linear
#check ParallelComplexStructure.theorem_1_9_of_uniformization

#check ParallelComplexStructure.dimension_le
#check KahlerRigidity.dimension_gap
#check KahlerRigidity.flat_cover_rigidity
#print axioms ParallelComplexStructure.dimension_le
#print axioms KahlerRigidity.polynomial_of_growth
#print axioms KahlerRigidity.harmonic_dimension
#print axioms KahlerRigidity.exists_extremal_coefficient
#print axioms KahlerRigidity.iterate_splitting
#print axioms KahlerRigidity.affine_of_holomorphic_lift
#print axioms KahlerRigidity.affine_deck_bound
#print axioms KahlerRigidity.flat_cover_simply_connected
#print axioms KahlerRigidity.first_rigidity
#print axioms KahlerRigidity.biholomorphic_isometry
#print axioms KahlerRigidity.compactFactorEquiv
#print axioms KahlerRigidity.harmonic_space_bound
#print axioms KahlerRigidity.volume_growth_of_limit_alternative
#print axioms KahlerRigidity.second_rigidity_of_limit_alternative
#print axioms KahlerRigidity.weighted_dimension
#print axioms KahlerRigidity.polynomial_of_differentiable_growth
#print axioms KahlerRigidity.euclidean_dimension
#print axioms KahlerRigidity.compact_factor_dimension
#print axioms KahlerRigidity.unitary_affine
#print axioms KahlerRigidity.ThreeCircle.order_le
#print axioms KahlerRigidity.AnalyticCoordinates.orderBound
#print axioms KahlerRigidity.AnalyticCoordinates.jet_injective
#print axioms KahlerRigidity.AnalyticCoordinates.dimension_le
#print axioms KahlerRigidity.FlatAt.dimension
#print axioms KahlerRigidity.first_dimension_dichotomy
#print axioms KahlerRigidity.geometric_iteration
#print axioms KahlerRigidity.first_rigidity_of_line_splitting
#print axioms KahlerRigidity.lap_eq_zero_iff
#print axioms KahlerRigidity.constant_of_conjugate_mem
#print axioms KahlerRigidity.independent_of_fixed
#print axioms KahlerRigidity.ThreeCircle.rescale
#print axioms KahlerRigidity.degree_of_normalized_limit
#print axioms KahlerRigidity.normalized_family
#print axioms KahlerRigidity.compactness_of_asymptotic_control
#print axioms KahlerRigidity.Comparison.moving_points
#print axioms KahlerRigidity.Comparison.compactness
#print axioms KahlerRigidity.ScalarCompactness.toLiuLimit
#print axioms KahlerRigidity.volume_growth_of_comparison
#print axioms KahlerRigidity.second_rigidity_of_comparison
#print axioms KahlerRigidity.ExampleMetric.complete
#print axioms KahlerRigidity.ExampleMetric.radial_asymptotic
#print axioms KahlerRigidity.ExampleMetric.productBisectional_nonneg
#print axioms KahlerRigidity.ExampleMetric.speed_sq
#print axioms KahlerRigidity.ExampleMetric.sections_dimension
#print axioms KahlerRigidity.ExampleMetric.product_kahler
#print axioms KahlerRigidity.covering_metric
#print axioms KahlerRigidity.centeredCoordinates
#print axioms KahlerRigidity.dimension_gap
#print axioms KahlerRigidity.flat_cover_rigidity

/- Equality, splitting, limit families, and examples. -/
#print axioms ParallelComplexStructure.theorem_1_5
#print axioms ParallelComplexStructure.curvature_zero_of_maximal
#print axioms ParallelComplexStructure.flat_holomorphic_exponential
#print axioms ParallelComplexStructure.flat_of_holomorphic_exponential
#print axioms ParallelComplexStructure.linear_growth_isometry
#print axioms ParallelComplexStructure.theorem_1_6_linear
#print axioms ParallelComplexStructure.linear_dimension_eq_iff
#print axioms ParallelComplexStructure.theorem_1_6_curve
#print axioms ParallelComplexStructure.curve_dimension_gap
#print axioms ParallelComplexStructure.exists_universal_cover
#print axioms ParallelComplexStructure.orderBound_complete
#print axioms ParallelComplexStructure.dimension_le_complete
#print axioms ParallelComplexStructure.extremal_rank
#print axioms ParallelComplexStructure.extremal_growth_at_every_point
#print axioms ParallelComplexStructure.maximal_jet_bijective
#print axioms ParallelComplexStructure.prescribed_extremal
#print axioms ParallelComplexStructure.extremal_avoiding_subspace
#print axioms ParallelComplexStructure.null_tangent_of_power_bound
#print axioms ParallelComplexStructure.null_chart_span
#print axioms ParallelComplexStructure.chart_surjective_of_threshold
#print axioms ParallelComplexStructure.dimension_gap_of_positive_point
#print axioms ParallelComplexStructure.linear_metric_splitting
#print axioms ParallelComplexStructure.linear_holomorphic_splitting
#print axioms ParallelComplexStructure.linear_biholomorphic_product
#print axioms ParallelComplexStructure.biholomorphic_product_of_threshold
#print axioms ParallelComplexStructure.theorem_1_6_of_splitting
#print axioms ParallelComplexStructure.dimension_gap_of_splitting
#print axioms ParallelComplexStructure.theorem_1_7
#print axioms ParallelComplexStructure.threshold_iff_growth
#print axioms ParallelComplexStructure.varying_holomorphic_limit
#print axioms ParallelComplexStructure.high_growth_coordinates
#print axioms ParallelComplexStructure.high_growth_field
#print axioms KahlerLift.flat_cover
#print axioms KahlerLift.dimension_le
#print axioms KahlerFactor.Decomposition.residual_extremal
#print axioms KahlerFactor.Decomposition.theorem_3_1_of_splitting
#print axioms KahlerFactor.realized_degree
#print axioms KahlerFactor.linear_extremal_factor
#print axioms KahlerFactor.Extremal.affine_jacobi_segments
#print axioms ParallelTranslation.preserves_complex_structure
#print axioms ParallelTranslation.holomorphic_action
#print axioms ParallelTranslation.dist_sq
#print axioms radial_descent
#print axioms normalized_subfamily
#print axioms BlowDown.varying_limit_family
#print axioms varying_limit_polynomials
#print axioms GrowthFieldGenerators.open_separation
#print axioms GrowthFieldGenerators.rational_identity
#print axioms CompactFactor.product_dimension
#print axioms CompactFactor.volume_ratio_tendsto_zero
#print axioms CompactFactor.ProjectiveLine.coordinate_sharpness
#print axioms CompactFactor.ProjectiveLine.global_bisectional_chart
#print axioms ExampleMetric.ProductGeometry.proposition_5_1
#print axioms ExampleMetric.ProductGeometry.sharpness

#check ParallelComplexStructure.theorem_1_5
#check ParallelComplexStructure.theorem_1_6_linear
#check ParallelComplexStructure.theorem_1_6_curve
#check ParallelComplexStructure.curve_dimension_gap
#check ParallelComplexStructure.null_chart_span
#check ParallelComplexStructure.chart_surjective_of_threshold
#check ParallelComplexStructure.dimension_gap_of_positive_point
#check ParallelComplexStructure.biholomorphic_product_of_threshold
#check ParallelComplexStructure.theorem_1_6_of_splitting
#check ParallelComplexStructure.theorem_1_7
#check ParallelComplexStructure.varying_holomorphic_limit
#check ParallelComplexStructure.high_growth_coordinates
#check ParallelComplexStructure.high_growth_field
#check KahlerFactor.linear_extremal_factor
#check CompactFactor.ProjectiveLine.coordinate_sharpness
#check ExampleMetric.ProductGeometry.sharpness

#print axioms CompactFactor.ProjectiveLine.projective_product_kahler
#print axioms CompactFactor.ProjectiveLine.horizontal_isometry
#print axioms CompactFactor.ProjectiveLine.intrinsic_complete
#print axioms CompactFactor.ProjectiveLine.global_cylinder_volume_bound
#print axioms CompactFactor.ProjectiveLine.global_not_maximal_volume_growth_of_projection
#print axioms CompactFactor.ProjectiveLine.intrinsic_sharpness
#check CompactFactor.ProjectiveLine.intrinsic_sharpness

/- The general first rigidity theorem and contact-set argument. -/
#print axioms ParallelComplexStructure.contact_radius
#print axioms ParallelComplexStructure.LogContact.max
#print axioms ParallelComplexStructure.LogContact.curvature_test
#print axioms ParallelComplexStructure.contact_bianchi_identity
#print axioms ParallelComplexStructure.ContactSet.vanish
#print axioms ParallelComplexStructure.curvature_zero_of_threshold
#print axioms ParallelComplexStructure.theorem_1_6
#print axioms ParallelComplexStructure.dimension_gap
#print axioms ParallelComplexStructure.theorem_1_9_curve_quadratic

#check ParallelComplexStructure.theorem_1_6
#check ParallelComplexStructure.dimension_gap
#check ParallelComplexStructure.theorem_1_9_curve_quadratic

#print axioms ParallelComplexStructure.theorem_1_9_curve
#print axioms ParallelComplexStructure.finite_fundamental_group_of_threshold
#print axioms ParallelComplexStructure.theorem_1_9_of_simply_connected_lift
#print axioms ParallelComplexStructure.high_growth_finite_coordinates
#print axioms ParallelComplexStructure.UniformWeight.weak_weighted_approximation
#print axioms ParallelComplexStructure.UniformWeight.in_energy_of_test_bound
#check ParallelComplexStructure.theorem_1_9_curve

#print axioms ParallelComplexStructure.holomorphic_of_smooth_and_linear
#print axioms ParallelComplexStructure.UniformWeight.weak_harmonic
#print axioms ParallelComplexStructure.UniformWeight.smooth_harmonic_representative
#print axioms ParallelComplexStructure.UniformWeight.local_energy
#print axioms ParallelComplexStructure.UniformWeight.smooth_weighted_approximation
#print axioms ParallelComplexStructure.holomorphic_weighted_approximation
#print axioms ParallelComplexStructure.regular_sheet_interpolation
#print axioms ParallelComplexStructure.high_growth_finite_fibers
#print axioms ParallelComplexStructure.high_growth_open_embedding
#print axioms ParallelComplexStructure.high_growth_mass
#check ParallelComplexStructure.high_growth_finite_fibers
#check ParallelComplexStructure.high_growth_open_embedding

#print axioms ParallelComplexStructure.high_growth_finite_volume
#print axioms ParallelComplexStructure.high_growth_envelope
#print axioms ParallelComplexStructure.polynomial_growth_of_division
#print axioms ParallelComplexStructure.polynomial_growth_of_division_ricci
#print axioms ParallelComplexStructure.polynomial_growth_surjective
#print axioms ParallelComplexStructure.Jacobian.jacSq_plane
#print axioms ParallelComplexStructure.Jacobian.jacSq_growth
#print axioms ParallelComplexStructure.Jacobian.density_strict
#print axioms ParallelComplexStructure.exists_strict_envelope
#print axioms KahlerFactor.split_of_linear
#print axioms KahlerFactor.split_of_order_one
#print axioms KahlerFactor.splittingThrough_of_linear
#check KahlerFactor.split_of_order_one
#check ParallelComplexStructure.high_growth_envelope

#print axioms ParallelComplexStructure.high_growth_strict_weight
#print axioms ParallelComplexStructure.realInverseCharts
#print axioms ParallelComplexStructure.localSmoothable_of_strictViscosity
#print axioms ParallelComplexStructure.exists_global_pole
#print axioms ParallelComplexStructure.LocalPSH.smooth_on_ball
#print axioms ParallelComplexStructure.LocalPSH.StrictOn.submean
#print axioms ParallelComplexStructure.Jacobian.area_map
#print axioms ParallelComplexStructure.Jacobian.surface_distribution
#print axioms ParallelComplexStructure.UniformWeight.weak_weighted_complex
#print axioms ParallelComplexStructure.UniformWeight.uniform_complex_bound
#check ParallelComplexStructure.high_growth_strict_weight

#print axioms ParallelComplexStructure.high_growth_coordinates_at
#print axioms ParallelComplexStructure.high_growth_on_compact
#print axioms ParallelComplexStructure.polynomial_interpolation
#print axioms ParallelComplexStructure.high_growth_jets
#print axioms ParallelComplexStructure.high_growth_separates
#print axioms ParallelComplexStructure.high_growth_surface_degree
#print axioms ParallelComplexStructure.OuterPotentials.extend
#print axioms Liu.GrowthApproximation.holomorphic_approximation
#print axioms Liu.GrowthApproximation.proper_holomorphic
#check ParallelComplexStructure.high_growth_on_compact

#print axioms KahlerFactor.theorem_2_5
#print axioms KahlerFactor.Decomposition.theorem_3_1
#print axioms KahlerFactor.corollary_3_2
#print axioms KahlerFactor.splittingThrough
#print axioms ParallelComplexStructure.theorem_1_6_by_splitting
#print axioms ParallelComplexStructure.UniformWeight.domain_solution
#print axioms ParallelComplexStructure.UniformWeight.DomainSolution.smooth_interior
#check KahlerFactor.theorem_2_5
#check KahlerFactor.Decomposition.theorem_3_1
#check ParallelComplexStructure.theorem_1_6_by_splitting

#print axioms ParallelComplexStructure.ball_weighted_estimate
#print axioms ParallelComplexStructure.global_weighted_estimate
#print axioms ParallelComplexStructure.VectorWeight.bochner
#print axioms ParallelComplexStructure.VectorWeight.local_energy_decomposition
#print axioms ParallelComplexStructure.VectorWeight.field_from_test_estimate
#print axioms ParallelComplexStructure.real_weight_family_of_preserving
#print axioms ParallelComplexStructure.uniformization_of_eigenfunctions
#print axioms Liu.GrowthApproximation.growth_splitting
#print axioms Liu.GrowthApproximation.real_projection_estimate

#print axioms ParallelComplexStructure.theorem_1_6_paper
#print axioms ParallelComplexStructure.theorem_6_2
#print axioms ParallelComplexStructure.theorem_1_7_large_order
#print axioms ParallelComplexStructure.theorem_1_7_real
#print axioms ParallelComplexStructure.theorem_2_4
#print axioms ParallelComplexStructure.theorem_2_4_nonzero
#print axioms ParallelComplexStructure.theorem_2_4_real
#print axioms ParallelComplexStructure.remark_4_2
#print axioms ParallelComplexStructure.strict_weight_of_proper
#print axioms ParallelComplexStructure.VectorWeight.weak_holomorphic
#print axioms ParallelComplexStructure.VectorWeight.weak_tangent_estimate
#print axioms ParallelComplexStructure.VectorWeight.holomorphic_operator
#print axioms ParallelComplexStructure.euler_of_local
#print axioms ParallelComplexStructure.uniformization_of_control_euler
#print axioms KahlerFactor.theorem_2_5_of_equality
#print axioms KahlerLift.lemma_2_6
#print axioms theorem_2_7
#print axioms theorem_2_8
#print axioms biholomorphic_isometry_iff
#print axioms PaperMixed.mixed_dimension
#print axioms PaperMixed.lemma_2_9
#print axioms PaperMixed.remark_2_10
#print axioms PaperMixed.remark_2_11_i
#print axioms PaperMixed.remark_2_11_ii
#print axioms KahlerLift.theorem_3_3_by_translation
#print axioms lemma_3_4
#print axioms PaperDeck.isometry_fixed_point
#print axioms PaperMixed.candidate_maximum
#print axioms PaperMixed.liuThreshold_gap
#print axioms ExampleMetric.ProductGeometry.rotational_symmetry
#print axioms ExampleMetric.ProductGeometry.infinitely_many_sharp_metrics
#print axioms ExampleMetric.ProductGeometry.parameter_eq_of_biholomorphic_isometry

#check ParallelComplexStructure.theorem_1_6_paper
#check ParallelComplexStructure.theorem_6_2
#check ParallelComplexStructure.theorem_1_7_real
#check ParallelComplexStructure.theorem_2_4_real
#check KahlerFactor.theorem_2_5_of_equality
#check PaperMixed.mixed_dimension
#check KahlerLift.theorem_3_3_by_translation
#check ExampleMetric.ProductGeometry.parameter_eq_of_biholomorphic_isometry

#print axioms ParallelComplexStructure.real_dimension_of_atlas
#print axioms ParallelComplexStructure.covariantVanishing_iff
#print axioms ParallelComplexStructure.hasOrder_iff_covariant
#print axioms ParallelComplexStructure.covariantOrder_eq
#print axioms ParallelComplexStructure.theorem_2_4_covariant
#print axioms KahlerFactor.theorem_2_5_covariant
#check ParallelComplexStructure.theorem_2_4_covariant
#check KahlerFactor.theorem_2_5_covariant

#print axioms PaperMixed.lemma_4_4
#print axioms PaperMixed.lemma_4_5
#print axioms PaperMixed.intersection_euclidean
#print axioms PaperMixed.real_space_bound
#print axioms PaperMixed.mixed_space_bound
#check PaperMixed.lemma_4_4
#check PaperMixed.lemma_4_5
