import RigidityCompactness
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
# Axiom and dependency checks

Check every declaration in the local imports. Separately traverse the
proof terms for both compactness arguments, the simultaneous limits
and the second rigidity theorem. Check uniformization independently
of either dimension estimate.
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
  unless cc == 365 && paper == 665 && apps == 135 && roots == 1 do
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
    ``KahlerRigidity.CheegerColding.varying_limit_polynomials,
    ``KahlerRigidity.CheegerColding.BlowDown.varying_limit_family,
    ``KahlerRigidity.normalized_subfamily,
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
  let mixed ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.mixed_polynomial_limit true
  let mixedSteps := #[
    ``KahlerRigidity.Liu.ParallelComplexStructure.varying_mixed_limit,
    ``KahlerRigidity.Liu.ParallelComplexStructure.blowdown_mixed_coordinates,
    ``KahlerRigidity.Liu.ParallelComplexStructure.varying_holomorphic_limit,
    ``KahlerRigidity.CheegerColding.MixedLimit.fixed_source,
    ``KahlerRigidity.CheegerColding.MixedLimit.fixed_source_compression,
    ``KahlerRigidity.CheegerColding.MixedLimit.polynomial_compression,
    ``KahlerRigidity.CheegerColding.MixedLimit.complex_derivative_tendsto,
    ``KahlerRigidity.CheegerColding.MixedLimit.derivative_tendsto,
    ``KahlerRigidity.CheegerColding.MixedLimit.common_sequence,
    ``KahlerRigidity.CheegerColding.MixedLimit.adapted_coordinates]
  for n in mixedSteps do
    unless mixed.contains n do throwError "Missing mixed-coordinate step {n}"
  logInfo m!"Verified {mixedSteps.size} proof references for the mixed part of Lemma 4.1."
  let sectionFour ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8_section_four true
  let sectionSteps := #[
    ``CheegerColding.ricci_measured_compactness,
    ``CheegerColding.BlowDown.compactness_at_infinity,
    ``KahlerRigidity.Liu.ParallelComplexStructure.dimension_bound_via_conjugation,
    ``KahlerRigidity.Liu.ParallelComplexStructure.collapsed_measured_limit,
    ``KahlerRigidity.Liu.ParallelComplexStructure.varying_holomorphic_limit,
    ``KahlerRigidity.CheegerColding.MixedLimit.fixed_source_compression,
    ``KahlerRigidity.CheegerColding.MixedLimit.polynomial_compression,
    ``KahlerRigidity.CheegerColding.MixedLimit.compressed_space_bound,
    ``KahlerRigidity.CheegerColding.MixedLimit.LocalCR.real_lap,
    ``KahlerRigidity.CheegerColding.MixedLimit.mixed_lap_square,
    ``KahlerRigidity.CheegerColding.MixedLimit.lap_of_mixed_harmonic,
    ``KahlerRigidity.CheegerColding.MixedLimit.finrank_mixedImage,
    ``KahlerRigidity.CheegerColding.MixedLimit.LocalCR.harmonic,
    ``KahlerRigidity.section_four_bound,
    ``KahlerRigidity.conjugate_dimension_bound,
    ``KahlerRigidity.finrank_conjugateSpace,
    ``KahlerRigidity.finrank_harmonic_twice,
    ``KahlerRigidity.finrank_harmonic_add_le,
    ``KahlerRigidity.laplace_surjective,
    ``KahlerRigidity.finrank_independent_of_real,
    ``KahlerRigidity.independent_real_vars,
    ``KahlerRigidity.gradient_orthogonal,
    ``KahlerRigidity.pderiv_zero_of_conjugate_gradient]
  for n in sectionSteps do
    unless sectionFour.contains n do throwError "Missing Section 4 proof step {n}"
  for n in #[root, ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8,
      ``KahlerRigidity.CheegerColding.isotropic_family_bound,
      ``KahlerRigidity.harmonic_space_bound] do
    if sectionFour.contains n then throwError "Unexpected Section 4 dependency {n}"
  logInfo m!"Verified {sectionSteps.size} references for the Section 4 proof of Theorem 1.8."

  let second ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_9 true
  let secondFull ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_9 false
  for n in compiled do
    if secondFull.contains n then throwError "Unexpected compiled dependency {n} in Theorem 1.9"
  let secondSteps := #[
    ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8_paper,
    ``KahlerRigidity.Liu.ParallelComplexStructure.dimension_bound_via_functions,
    ``KahlerRigidity.Liu.ParallelComplexStructure.lemma_4_1_real,
    ``KahlerRigidity.Liu.ParallelComplexStructure.lemma_4_1_mixed,
    ``KahlerRigidity.Liu.ParallelComplexStructure.lemma_4_1_and_4_3,
    ``KahlerRigidity.Liu.ParallelComplexStructure.section_four_real_limits,
    ``KahlerRigidity.Liu.ParallelComplexStructure.uniformization_of_maximal_volume_growth,
    ``KahlerRigidity.Liu.ParallelComplexStructure.proper_coordinates_of_volume,
    ``KahlerRigidity.Liu.ParallelComplexStructure.jet_control_of_volume,
    ``KahlerRigidity.Liu.ParallelComplexStructure.strict_weight_of_proper,
    ``KahlerRigidity.Liu.ParallelComplexStructure.weight_sublevel_compact,
    ``KahlerRigidity.Liu.ParallelComplexStructure.ball_weighted_estimate,
    ``KahlerRigidity.Liu.ParallelComplexStructure.global_weighted_estimate,
    ``KahlerRigidity.Liu.ParallelComplexStructure.local_euler_of_vector_solve,
    ``KahlerRigidity.Liu.ParallelComplexStructure.sharp_radial_homogeneity_of_volume,
    ``KahlerRigidity.Liu.ParallelComplexStructure.uniformization_of_control_euler,
    ``KahlerRigidity.Liu.ParallelComplexStructure.euler_of_local,
    ``KahlerRigidity.Liu.ParallelComplexStructure.real_weight_family_of_control,
    ``KahlerRigidity.Liu.ParallelComplexStructure.tangent_of_control,
    ``KahlerRigidity.Liu.ParallelComplexStructure.uniformization_of_control_eigenfunctions,
    ``KahlerRigidity.Liu.ParallelComplexStructure.coordinates_of_control,
    ``KahlerRigidity.Liu.ParallelComplexStructure.jets_of_control,
    ``KahlerRigidity.Liu.ParallelComplexStructure.separates_of_control,
    ``KahlerRigidity.Liu.ParallelComplexStructure.interpolation_of_control,
    ``KahlerRigidity.Liu.ParallelComplexStructure.jet_tendsto_of_lower,
    ``KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight.domain_solution,
    ``KahlerRigidity.Liu.ParallelComplexStructure.real_dimension_of_atlas,
    ``KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight.weak_holomorphic,
    ``KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight.cutoff_test_bound,
    ``KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight.approximable_near,
    ``KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight.local_energy_decomposition,
    ``KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight.scalar_approximable,
    ``KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight.localized_dirPair,
    ``KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight.energy_localize,
    ``KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight.holomorphic_operator,
    ``KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight.weak_tangent_estimate,
    ``KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight.field_from_test_estimate,
    ``KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight.bochner,
    ``KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight.green,
    ``CheegerColding.ConePotential.vector_solve,
    ``CheegerColding.ConePotential.vector_approximation,
    ``CheegerColding.ConePotential.proper_holomorphic_of_solve,
    ``CheegerColding.ConePotential.scale_separation_of_solve,
    ``CheegerColding.ConePotential.ball_solve,
    ``CheegerColding.ConePotential.global_solve,
    ``CheegerColding.ConePotential.shell_poles_of_solve,
    ``CheegerColding.ConePotential.shell_rank_step,
    ``KahlerRigidity.Liu.GrowthApproximation.real_projection_estimate,
    ``KahlerRigidity.Liu.GrowthApproximation.proper_holomorphic,
    ``KahlerRigidity.Liu.GrowthApproximation.growth_splitting,
    ``CheegerColding.ricci_measured_compactness,
    ``CheegerColding.BlowDown.compactness_at_infinity,
    ``KahlerRigidity.Richberg.AffineBand.strictify,
    ``KahlerRigidity.Richberg.AffineBand.patches,
    ``KahlerRigidity.Richberg.AffineBand.line_gap,
    ``KahlerRigidity.Richberg.Patches.strict,
    ``KahlerRigidity.PaperMixed.lemma_4_4,
    ``KahlerRigidity.PaperMixed.lemma_4_5,
    ``KahlerRigidity.PaperMixed.fixed_square_sum,
    ``KahlerRigidity.PaperMixed.independent_by_coefficients,
    ``KahlerRigidity.PaperMixed.real_space_bound,
    ``KahlerRigidity.PaperMixed.mixed_space_bound,
    ``KahlerRigidity.PaperMixed.one_real_axis_bound,
    ``KahlerRigidity.PaperMixed.lemma_2_9,
    ``KahlerRigidity.PaperMixed.remark_2_10]
  for n in secondSteps do
    unless second.contains n do throwError "Missing Theorem 1.9 proof step {n}"
  for n in #[`KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_9_of_uniformization,
      `KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_9_of_simply_connected_lift,
      `KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8,
      `KahlerRigidity.Liu.ParallelComplexStructure.uniform_volume_lower,
      `KahlerRigidity.Liu.ParallelComplexStructure.jet_control_of_threshold,
      `KahlerRigidity.Liu.ParallelComplexStructure.high_growth_coordinates_at,
      `KahlerRigidity.Liu.ParallelComplexStructure.uniformization_of_local_euler] do
    if secondFull.contains n then throwError "Unexpected dependency {n} in Theorem 1.9"
  logInfo m!"Verified {secondSteps.size} proof references for Theorem 1.9."

  let ul ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.uniformization_of_maximal_volume_growth false
  for n in #[``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8_paper,
      ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8_section_four,
      ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8,
      ``KahlerRigidity.Liu.ParallelComplexStructure.jet_control_of_threshold,
      ``KahlerRigidity.Liu.ParallelComplexStructure.high_growth_strict_weight] do
    if ul.contains n then throwError "Unexpected dimension-threshold dependency {n} in uniformization"
  logInfo "Uniformization is independent of the dimension comparisons and the threshold weight."

  let paired ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.section_four_mixed_limits true
  let pairedSteps := #[
    ``KahlerRigidity.Liu.ParallelComplexStructure.section_four_real_limits,
    ``KahlerRigidity.Liu.ParallelComplexStructure.varying_holomorphic_limit,
    ``KahlerRigidity.CheegerColding.BlowDown.chart_convergence,
    ``KahlerRigidity.CheegerColding.BlowDown.ChartConvergence.reindex,
    ``KahlerRigidity.CheegerColding.MixedLimit.fixed_source_compression,
    ``KahlerRigidity.CheegerColding.MixedLimit.mixed_lap_square]
  for n in pairedSteps do
    unless paired.contains n do throwError "Missing simultaneous limit step {n}"
  logInfo m!"Verified {pairedSteps.size} proof references for the simultaneous limits in Section 4."

  let joint ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.rigidity_theorems true
  let jointSteps := #[
    ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_5,
    ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_6_paper,
    ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8_paper,
    ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_9,
    ``KahlerRigidity.Liu.ParallelComplexStructure.real_dimension_of_atlas,
    ``KahlerRigidity.KahlerFactor.corollary_3_2,
    ``KahlerRigidity.PaperDeck.translation_invariant,
    ``KahlerRigidity.Liu.ParallelComplexStructure.uniformization_of_maximal_volume_growth]
  for n in jointSteps do
    unless joint.contains n do throwError "Missing the joint rigidity theorem proof step {n}"
  logInfo m!"Verified {jointSteps.size} proof references for the joint rigidity theorem."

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
  for n in #[``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_6,
      ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_6_of_splitting,
      ``KahlerRigidity.Liu.ParallelComplexStructure.real_dimension_of_threshold,
      ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8] do
    if joint.contains n then throwError "Unexpected alternate proof {n} in the joint theorem"


  let liu ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_7_paper true
  let liuSteps := #[
    ``KahlerRigidity.Liu.ParallelComplexStructure.section_four_geometry,
    ``KahlerRigidity.Liu.ParallelComplexStructure.remark_4_2_via_limits,
    ``KahlerRigidity.Liu.ParallelComplexStructure.dimension_below_liu_threshold,
    ``KahlerRigidity.Liu.ParallelComplexStructure.lemma_4_1_real,
    ``KahlerRigidity.Liu.ParallelComplexStructure.lemma_4_1_mixed,
    ``KahlerRigidity.Liu.ParallelComplexStructure.lemma_4_1_and_4_3,
    ``KahlerRigidity.PaperMixed.difference_bound,
    ``KahlerRigidity.PaperMixed.candidate_maximum,
    ``KahlerRigidity.PaperMixed.lemma_2_9,
    ``KahlerRigidity.PaperMixed.remark_2_10]
  for n in liuSteps do
    unless liu.contains n do throwError "Missing Liu's original comparison in Section 4.1 proof step {n}"
  logInfo m!"Verified {liuSteps.size} proof references for Liu's original comparison in Section 4.1."
  for n in #[``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8_paper,
      ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8_section_four,
      ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8,
      ``KahlerRigidity.PaperMixed.intersection_inequality] do
    if liu.contains n then throwError "Unexpected sharp-threshold dependency {n} in Section 4.1"
  logInfo "The original dimension comparison is independent of the sharp bound."

  let functions ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8_paper true
  let functionsSteps := #[
    ``KahlerRigidity.Liu.ParallelComplexStructure.collapsed_measured_limit_paper,
    ``KahlerRigidity.Liu.ParallelComplexStructure.section_four_geometry,
    ``KahlerRigidity.Liu.ParallelComplexStructure.dimension_bound_via_functions,
    ``KahlerRigidity.Liu.ParallelComplexStructure.lemma_4_1_real,
    ``KahlerRigidity.Liu.ParallelComplexStructure.lemma_4_1_mixed,
    ``KahlerRigidity.Liu.ParallelComplexStructure.lemma_4_1_and_4_3,
    ``KahlerRigidity.Liu.ParallelComplexStructure.section_four_real_limits,
    ``KahlerRigidity.CheegerColding.BlowDown.chart_convergence,
    ``KahlerRigidity.CheegerColding.BlowDown.ChartConvergence.reindex,
    ``KahlerRigidity.CheegerColding.MixedLimit.fixed_source_compression,
    ``KahlerRigidity.CheegerColding.MixedLimit.adapted_coordinates,
    ``KahlerRigidity.CheegerColding.MixedLimit.LocalCR.harmonic,
    ``KahlerRigidity.CheegerColding.MixedLimit.EntireSlices.mixed_eval,
    ``KahlerRigidity.PaperMixed.real_space_bound,
    ``KahlerRigidity.PaperMixed.mixed_space_bound,
    ``KahlerRigidity.PaperMixed.real_intersection_bound,
    ``KahlerRigidity.PaperMixed.mixed_intersection_bound,
    ``KahlerRigidity.PaperMixed.one_real_axis_bound,
    ``KahlerRigidity.PaperMixed.intersection_euclidean,
    ``KahlerRigidity.PaperMixed.lemma_4_4,
    ``KahlerRigidity.PaperMixed.lemma_4_5,
    ``KahlerRigidity.PaperMixed.independent_by_coefficients,
    ``KahlerRigidity.PaperMixed.fixed_square_sum,
    ``KahlerRigidity.PaperMixed.lemma_2_9,
    ``KahlerRigidity.PaperMixed.remark_2_10]
  for n in functionsSteps do
    unless functions.contains n do throwError "Missing the function spaces in Section 4.2 proof step {n}"
  logInfo m!"Verified {functionsSteps.size} proof references for the function spaces in Section 4.2."
  for n in #[root,``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8_section_four,
      ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8,
      ``KahlerRigidity.CheegerColding.isotropic_family_bound,
      ``KahlerRigidity.independent_real_vars] do
    if functions.contains n then throwError "Unexpected alternative dependency {n} in Section 4.2"
  logInfo "The function space proof uses the coefficient induction."

  let projective ← walk ``KahlerRigidity.ProjectiveCharts.projective_line_equivalence true
  let projectiveSteps := #[
    ``KahlerRigidity.ProjectiveCharts.line_forward,
    ``KahlerRigidity.ProjectiveCharts.line_backward,
    ``KahlerRigidity.ProjectiveCharts.line_parameter,
    ``KahlerRigidity.ProjectiveCharts.line_bijective]
  for n in projectiveSteps do
    unless projective.contains n do throwError "Missing the projective line identification proof step {n}"
  logInfo m!"Verified {projectiveSteps.size} proof references for the projective line identification."

  let sectional ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.sectionalNullSpan_eq_top true
  let sectionalSteps := #[
    ``KahlerRigidity.Liu.ParallelComplexStructure.dimension_le_sectionalNullSpan,
    ``KahlerRigidity.Liu.ParallelComplexStructure.peak_in_sectionalNullSpan,
    ``KahlerRigidity.homogeneous_detection_bound,
    ``KahlerRigidity.Liu.ParallelComplexStructure.null_tangent_of_power_bound_of_sectional]
  for n in sectionalSteps do
    unless sectional.contains n do throwError "Missing the sectional null directions proof step {n}"
  logInfo m!"Verified {sectionalSteps.size} proof references for the sectional null directions."

  for n in #[``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_6,
      ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_6_paper,
      ``KahlerRigidity.Liu.ParallelComplexStructure.null_chart_span] do
    if sectional.contains n then throwError "Unexpected bisectional proof dependency {n}"

  let sharp ← walk ``KahlerRigidity.sharp_thresholds true
  let sharpSteps := #[
    ``KahlerRigidity.forcesFlat_iff,
    ``KahlerRigidity.forcesMaximalVolume_iff,
    ``KahlerRigidity.forcesBiholomorphism_iff,
    ``KahlerRigidity.ExampleMetric.ProductGeometry.sharpness,
    ``KahlerRigidity.CompactFactor.ProjectiveLine.intrinsic_sharpness,
    ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_6_paper,
    ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8_paper,
    ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_9]
  for n in sharpSteps do
    unless sharp.contains n do throwError "Missing optimality of the three thresholds proof step {n}"
  logInfo m!"Verified {sharpSteps.size} proof references for optimality of the three thresholds."

  let geom ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.section_four_geometry true
  let geomSteps := #[
    ``CheegerColding.BlowDown.AtInfinity.collapsed_dimension,
    ``CheegerColding.BlowDown.MovingLimit.collapsed_dimension,
    ``CheegerColding.BlowDown.MovingLimit.increase_rank,
    ``CheegerColding.BlowDown.MovingLimit.increase_of_extensions,
    ``CheegerColding.BlowDown.MovingLimit.of_rescalings,
    ``CheegerColding.BlowDown.MovingLimit.positive_ratio,
    ``CheegerColding.BlowDown.MovingLimit.no_full_factor,
    ``CheegerColding.BlowDown.MovingLimit.product_blowup,
    ``CheegerColding.BlowDown.MovingLimit.rank_lt_of_dimension,
    ``CheegerColding.BlowDown.line_in_residual,
    ``CheegerColding.BlowDown.residual_pole,
    ``CheegerColding.BlowDown.residual_between,
    ``CheegerColding.BlowDown.splitsResidualLines,
    ``CheegerColding.BlowDown.large_residual_annulus,
    ``CheegerColding.PointedLimit.large_extension_set,
    ``CheegerColding.PointedLimit.radial_extension_off_small_set,
    ``CheegerColding.PointedLimit.radial_bad_dimension,
    ``CheegerColding.radial_bad_dimension,
    ``CheegerColding.CompactRadialComparison.radial_bad_cover,
    ``CheegerColding.CompactRadialComparison.radial_bad_packing,
    ``CheegerColding.CompactRadialComparison.uniform_ball_lower,
    ``CheegerColding.dimH_le_of_dyadic_covers,
    ``CheegerColding.rich_blowup,
    ``CheegerColding.RichBlowup.select_ball,
    ``CheegerColding.RichBlowup.iterate,
    ``CheegerColding.RichBlowup.limit_measure,
    ``CheegerColding.RichBlowup.transfer,
    ``CheegerColding.compact_null_cover_real,
    ``CheegerColding.PointedLimit.line_of_distant_poles,
    ``CheegerColding.PointedLimit.dimension_of_noncollapse,
    ``CheegerColding.TangentAt.noncollapse,
    ``KahlerRigidity.Liu.ParallelComplexStructure.dimension_at_infinity,
    ``KahlerRigidity.Liu.ParallelComplexStructure.compactness_at_infinity]
  for n in geomSteps do
    unless geom.contains n do throwError "Missing the Hausdorff dimension drop proof step {n}"
  logInfo m!"Verified {geomSteps.size} proof references for the Hausdorff dimension drop."

  let card ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.rigidity_by_rank true
  let cardSteps := #[
    ``KahlerRigidity.Liu.ParallelComplexStructure.rigidity_theorems,
    ``KahlerRigidity.Liu.ParallelComplexStructure.orderBound_complete,
    ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_6_2_rank,
    ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_6_2,
    ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_6_paper,
    ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8_paper,
    ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_9]
  for n in cardSteps do
    unless card.contains n do throwError "Missing proof step {n} for rigidity with cardinal dimensions"
  logInfo m!"Verified {cardSteps.size} proof references for rigidity with cardinal dimensions."

  let realDim ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.growth_rank_real true
  let realDimSteps := #[
    ``KahlerRigidity.AnalyticCoordinates.realPoincareSiegelPolynomial_injective,
    ``KahlerRigidity.Liu.ParallelComplexStructure.orderBound_complete_of_sectional,
    ``KahlerRigidity.Liu.ParallelComplexStructure.orderBound,
    ``KahlerRigidity.Liu.ParallelComplexStructure.threeCircle]
  for n in realDimSteps do
    unless realDim.contains n do throwError "Missing proof step {n} for the real growth bound"
  logInfo m!"Verified {realDimSteps.size} proof references for the real growth bound."

  let realEu ← walk ``KahlerRigidity.euclidean_real_rank true
  let realEuSteps := #[
    ``KahlerRigidity.euclidean_real_growth_eq,
    ``KahlerRigidity.theorem_2_7,
    ``KahlerRigidity.coeff_mem_of_eval_mem,
    ``KahlerRigidity.coeff_dilate,
    ``KahlerRigidity.eval_dilate,
    ``KahlerRigidity.growth_of_polynomial]
  for n in realEuSteps do
    unless realEu.contains n do throwError "Missing proof step {n} for the exact Euclidean value"
  logInfo m!"Verified {realEuSteps.size} proof references for the exact Euclidean value."

  let attained ← walk ``KahlerRigidity.largest_and_second_largest true
  let attainedSteps := #[
    ``KahlerRigidity.first_dimension_attained,
    ``KahlerRigidity.second_dimension_attained,
    ``KahlerRigidity.ExampleMetric.ProductGeometry.orthonormal_coordinates,
    ``KahlerRigidity.ExampleMetric.ProductGeometry.endpoint_dimension,
    ``KahlerRigidity.ExampleMetric.ProductGeometry.endpoint_distance,
    ``KahlerRigidity.ExampleMetric.ProductGeometry.endpoint_complete,
    ``KahlerRigidity.ExampleMetric.ProductGeometry.endpoint_bisectional,
    ``KahlerRigidity.ExampleMetric.ProductGeometry.maximal_attainment,
    ``KahlerRigidity.ExampleMetric.ProductGeometry.sharpness,
    ``KahlerRigidity.ExampleMetric.ProductGeometry.proposition_5_1,
    ``KahlerRigidity.polynomialEquiv,
    ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_6_paper,
    ``KahlerRigidity.Liu.ParallelComplexStructure.dimension_le_complete]
  for n in attainedSteps do
    unless attained.contains n do throwError "Missing proof step {n} for the two greatest dimensions"
  logInfo m!"Verified {attainedSteps.size} proof references for the two greatest dimensions."

  let mainProof ← walk ``KahlerRigidity.Liu.ParallelComplexStructure.paper_main_results true
  let mainSteps := #[
    ``KahlerRigidity.Liu.ParallelComplexStructure.growth_rank_real,
    ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_7_all_dimensions,
    ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_7_paper,
    ``KahlerRigidity.Liu.ParallelComplexStructure.volume_growth_of_dimension_zero,
    ``KahlerRigidity.Liu.ParallelComplexStructure.rigidity_by_rank,
    ``KahlerRigidity.Liu.ParallelComplexStructure.rigidity_theorems,
    ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_5,
    ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_6_paper,
    ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8_paper,
    ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_9]
  for n in mainSteps do
    unless mainProof.contains n do throwError "Missing Section 1 proof step {n}"
  logInfo m!"Verified {mainSteps.size} proof references for the joint Section 1 statement."

  let closedProof ← walk ``KahlerRigidity.PaperSupplement.from_closed_main true
  let closedProofSteps := #[
    ``KahlerRigidity.PaperSupplement.HermitianData.N_zero,
    ``KahlerRigidity.PaperSupplement.HermitianData.cyclic_identity,
    ``KahlerRigidity.PaperSupplement.HermitianData.parallel,
    ``KahlerRigidity.PaperSupplement.HermitianData.toParallel,
    ``KahlerRigidity.PaperSupplement.ComplexCurvature.bisectional_iff,
    ``KahlerRigidity.PaperSupplement.intrinsic_main,
    ``KahlerRigidity.Liu.ParallelComplexStructure.paper_main_results]
  for n in closedProofSteps do
    unless closedProof.contains n do throwError "Missing step {n} for the main results from a closed fundamental form"
  logInfo m!"Verified {closedProofSteps.size} proof references for the main results from a closed fundamental form."

  let sectionalProof ← walk ``KahlerRigidity.PaperSupplement.from_closed_sectional true
  let sectionalProofSteps := #[
    ``KahlerRigidity.PaperSupplement.HermitianData.parallel,
    ``KahlerRigidity.PaperSupplement.ComplexCurvature.sectional_iff,
    ``KahlerRigidity.PaperSupplement.intrinsic_sectional,
    ``KahlerRigidity.Liu.ParallelComplexStructure.theorem_6_2_rank]
  for n in sectionalProofSteps do
    unless sectionalProof.contains n do throwError "Missing step {n} for sectional rigidity from a closed fundamental form"
  logInfo m!"Verified {sectionalProofSteps.size} proof references for sectional rigidity from a closed fundamental form."

  let alternatingProof ← walk ``KahlerRigidity.PaperSupplement.Alternating.subsequence_matters true
  let alternatingProofSteps := #[
    ``KahlerRigidity.PaperSupplement.Alternating.no_two_dimensional_limit,
    ``KahlerRigidity.PaperSupplement.Alternating.only_constants,
    ``KahlerRigidity.PaperSupplement.Alternating.affine_form,
    ``KahlerRigidity.Liu.ParallelComplexStructure.lemma_4_1_and_4_3]
  for n in alternatingProofSteps do
    unless alternatingProof.contains n do throwError "Missing step {n} for the distinction between full sequences and subsequences"
  logInfo m!"Verified {alternatingProofSteps.size} proof references for the distinction between full sequences and subsequences."

#print axioms CheegerColding.ricci_measured_compactness
#print axioms CheegerColding.BlowDown.compactness_at_infinity
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.collapsed_measured_limit
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.collapsed_holomorphic_limit
#print axioms KahlerRigidity.CheegerColding.HolomorphicLimitFamily.square_limit
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8_via_compactness
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.mixed_polynomial_limit
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8_section_four
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.section_four_real_limits
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.section_four_mixed_limits
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.proper_coordinates_of_volume
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.jet_control_of_volume
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.uniformization_of_maximal_volume_growth
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.rigidity_theorems
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.lemma_4_1_and_4_3
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.lemma_4_1_real
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.lemma_4_1_mixed
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.dimension_bound_via_functions
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.dimension_below_liu_threshold
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_7_paper
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8_paper
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.bisectionalLowerBound_zero
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.sectionalLowerBound_iff
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.question_6_1_order_one
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.question_6_2_order_one
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.question_6_3_order_one
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.question_6_1_curve
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.question_6_2_curve
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.question_6_3_curve
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.yau_of_maximal_volume_growth
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.yau_of_dimension
#print axioms KahlerRigidity.ProjectiveCharts.projective_line_equivalence

#check KahlerRigidity.Liu.ParallelComplexStructure.lemma_4_1_and_4_3
#check KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_7_paper
#check KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8_paper
#check KahlerRigidity.Liu.ParallelComplexStructure.uniformization_of_maximal_volume_growth
#check KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_9
#check KahlerRigidity.Liu.ParallelComplexStructure.rigidity_theorems

#print axioms KahlerRigidity.Liu.ParallelComplexStructure.dimension_le_sectionalNullSpan
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.sectionalNullSpan_eq_top
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.dimension_le_of_positive_sectional_point
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.null_direction_of_third_threshold
#check KahlerRigidity.Liu.ParallelComplexStructure.dimension_le_sectionalNullSpan
#print axioms KahlerRigidity.sharp_thresholds
#check KahlerRigidity.sharp_thresholds
#print axioms CheegerColding.BlowDown.MovingLimit.collapsed_dimension
#check CheegerColding.BlowDown.MovingLimit.collapsed_dimension
#print axioms CheegerColding.BlowDown.AtInfinity.collapsed_dimension
#check CheegerColding.BlowDown.AtInfinity.collapsed_dimension
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.dimension_at_infinity
#check KahlerRigidity.Liu.ParallelComplexStructure.dimension_at_infinity
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.section_four_geometry
#check KahlerRigidity.Liu.ParallelComplexStructure.section_four_geometry
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.collapsed_measured_limit_paper
#check KahlerRigidity.Liu.ParallelComplexStructure.collapsed_measured_limit_paper
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_9
#print axioms KahlerRigidity.euclidean_real_growth_eq
#check KahlerRigidity.euclidean_real_growth_eq
#print axioms KahlerRigidity.euclidean_real_rank
#check KahlerRigidity.euclidean_real_rank
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.growth_rank_real
#check KahlerRigidity.Liu.ParallelComplexStructure.growth_rank_real
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.theorem_6_2_rank
#check KahlerRigidity.Liu.ParallelComplexStructure.theorem_6_2_rank
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.rigidity_by_rank
#check KahlerRigidity.Liu.ParallelComplexStructure.rigidity_by_rank
#print axioms KahlerRigidity.ExampleMetric.ProductGeometry.maximal_attainment
#check KahlerRigidity.ExampleMetric.ProductGeometry.maximal_attainment
#print axioms KahlerRigidity.largest_and_second_largest
#check KahlerRigidity.largest_and_second_largest
#print axioms KahlerRigidity.liu_criterion_iff
#check KahlerRigidity.liu_criterion_iff
#print axioms KahlerRigidity.uniform_large_order
#check KahlerRigidity.uniform_large_order
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.volume_growth_of_dimension_zero
#check KahlerRigidity.Liu.ParallelComplexStructure.volume_growth_of_dimension_zero
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_7_all_dimensions
#check KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_7_all_dimensions
#print axioms KahlerRigidity.Liu.ParallelComplexStructure.paper_main_results
#check KahlerRigidity.Liu.ParallelComplexStructure.paper_main_results
#print axioms KahlerRigidity.exponents_center_eq
#print axioms KahlerRigidity.degree_center_eq
#print axioms KahlerRigidity.realGrowth_center_eq
#print axioms KahlerRigidity.growthSpectrum_center_eq

#print axioms KahlerRigidity.PaperSupplement.from_closed_main
#print axioms KahlerRigidity.PaperSupplement.from_closed_large_order
#print axioms KahlerRigidity.PaperSupplement.from_closed_sectional
#print axioms KahlerRigidity.PaperSupplement.HermitianData.parallel
#print axioms KahlerRigidity.PaperSupplement.HermitianData.closed_of_parallel
#print axioms KahlerRigidity.PaperSupplement.HermitianData.compatible_of_atlas
#print axioms KahlerRigidity.PaperSupplement.ComplexCurvature.bisectional_iff
#print axioms KahlerRigidity.PaperSupplement.ComplexCurvature.sectional_iff
#print axioms KahlerRigidity.PaperSupplement.maximum_iff_nonzero
#print axioms KahlerRigidity.PaperSupplement.covariantVanishing_iff_le_orderAt
#print axioms KahlerRigidity.PaperSupplement.theorem_2_4_order
#print axioms KahlerRigidity.PaperSupplement.lift_invariant_any_codomain
#print axioms KahlerRigidity.PaperSupplement.lemma_2_9_all
#print axioms KahlerRigidity.PaperSupplement.remark_2_10_all
#print axioms KahlerRigidity.PaperSupplement.remark_2_11_i_all
#print axioms KahlerRigidity.PaperSupplement.remark_2_11_ii_all
#print axioms KahlerRigidity.PaperSupplement.constant_counterexample
#print axioms KahlerRigidity.PaperSupplement.no_real_variables
#print axioms KahlerRigidity.PaperSupplement.positive_order_needed
#print axioms KahlerRigidity.PaperSupplement.real_variable_needed
#print axioms KahlerRigidity.PaperSupplement.sharp_test
#print axioms KahlerRigidity.PaperSupplement.liu_maximum_test
#print axioms KahlerRigidity.PaperSupplement.Alternating.aligned_samples
#print axioms KahlerRigidity.PaperSupplement.Alternating.square_needs_degree_two
#print axioms KahlerRigidity.PaperSupplement.Alternating.measured
#print axioms KahlerRigidity.PaperSupplement.Alternating.no_two_dimensional_limit
#print axioms KahlerRigidity.PaperSupplement.Alternating.subsequence_matters
