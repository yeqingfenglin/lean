import RigidityCompactness
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
Search the actual kernel declarations loaded by a consumer. Inspect each
selected theorem separately. Direct references include both its type and
its value. Paths are computed from values alone, including proof terms.
This check complements, and does not assume the success of, the published
audit and replay scripts. It does not certify a translation from prose.
-/
open Lean Elab Command

set_option maxHeartbeats 0

private def projectModule (m : Name) : Bool :=
  (`KahlerRigidity).isPrefixOf m || (`CheegerColding).isPrefixOf m ||
  (`Applications).isPrefixOf m || m == `RigidityCompactness

private def selected : Array Name := #[
    `KahlerRigidity.Liu.ParallelComplexStructure.paper_main_results,
    `KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_5,
    `KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_6_paper,
    `KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_7_all_dimensions,
    `KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8_paper,
    `KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_9,
    `KahlerRigidity.Liu.ParallelComplexStructure.theorem_6_2_rank,
    `KahlerRigidity.Liu.ParallelComplexStructure.uniformization_of_maximal_volume_growth,
    `KahlerRigidity.Liu.ParallelComplexStructure.lemma_4_1_and_4_3,
    `KahlerRigidity.Liu.ParallelComplexStructure.section_four_geometry,
    `KahlerRigidity.Liu.ParallelComplexStructure.theorem_2_4_covariant,
    `KahlerRigidity.ExampleMetric.ProductGeometry.proposition_5_1,
    `KahlerRigidity.KahlerFactor.theorem_2_5_covariant,
    `KahlerRigidity.KahlerFactor.Decomposition.theorem_3_1,
    `KahlerRigidity.KahlerFactor.corollary_3_2,
    `KahlerRigidity.KahlerLift.theorem_3_3_by_translation,
    `KahlerRigidity.KahlerLift.lemma_2_6,
    `KahlerRigidity.theorem_2_7,
    `KahlerRigidity.theorem_2_8,
    `KahlerRigidity.PaperMixed.lemma_2_9,
    `KahlerRigidity.lemma_3_4,
    `KahlerRigidity.PaperMixed.lemma_4_4,
    `KahlerRigidity.PaperMixed.lemma_4_5,
    `KahlerRigidity.sharp_thresholds,
    `KahlerRigidity.largest_and_second_largest,
    `CheegerColding.ricci_measured_compactness,
    `CheegerColding.BlowDown.AtInfinity.collapsed_dimension,
    `KahlerRigidity.PaperSupplement.from_closed_main,
    `KahlerRigidity.PaperSupplement.from_closed_large_order,
    `KahlerRigidity.PaperSupplement.from_closed_sectional,
    `KahlerRigidity.PaperSupplement.HermitianData.parallel,
    `KahlerRigidity.PaperSupplement.HermitianData.closed_of_parallel,
    `KahlerRigidity.PaperSupplement.HermitianData.compatible_of_atlas,
    `KahlerRigidity.PaperSupplement.ComplexCurvature.bisectional_iff,
    `KahlerRigidity.PaperSupplement.ComplexCurvature.sectional_iff,
    `KahlerRigidity.PaperSupplement.maximum_iff_nonzero,
    `KahlerRigidity.PaperSupplement.covariantVanishing_iff_le_orderAt,
    `KahlerRigidity.PaperSupplement.theorem_2_4_order,
    `KahlerRigidity.PaperSupplement.lift_invariant_any_codomain,
    `KahlerRigidity.PaperSupplement.lemma_2_9_all,
    `KahlerRigidity.PaperSupplement.remark_2_10_all,
    `KahlerRigidity.PaperSupplement.remark_2_11_i_all,
    `KahlerRigidity.PaperSupplement.remark_2_11_ii_all,
    `KahlerRigidity.PaperSupplement.constant_counterexample,
    `KahlerRigidity.PaperSupplement.no_real_variables,
    `KahlerRigidity.PaperSupplement.positive_order_needed,
    `KahlerRigidity.PaperSupplement.real_variable_needed,
    `KahlerRigidity.PaperSupplement.sharp_test,
    `KahlerRigidity.PaperSupplement.liu_maximum_test,
    `KahlerRigidity.PaperSupplement.Alternating.aligned_samples,
    `KahlerRigidity.PaperSupplement.Alternating.square_needs_degree_two,
    `KahlerRigidity.PaperSupplement.Alternating.measured,
    `KahlerRigidity.PaperSupplement.Alternating.no_two_dimensional_limit,
    `KahlerRigidity.PaperSupplement.Alternating.subsequence_matters]

private def conditional : Array Name := #[
    `KahlerRigidity.iterate_splitting,
    `KahlerRigidity.first_rigidity,
    `KahlerRigidity.geometric_iteration,
    `KahlerRigidity.first_rigidity_of_line_splitting,
    `KahlerRigidity.dimension_gap,
    `KahlerRigidity.biholomorphic_isometry,
    `KahlerRigidity.first_dimension_dichotomy,
    `KahlerRigidity.KahlerFactor.Decomposition.theorem_3_1_of_splitting,
    `KahlerRigidity.KahlerFactor.flat_of_splitting,
    `KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_6_of_splitting,
    `KahlerRigidity.Liu.ParallelComplexStructure.dimension_gap_of_splitting,
    `KahlerRigidity.volume_growth_of_comparison,
    `KahlerRigidity.second_rigidity_of_comparison,
    `KahlerRigidity.second_rigidity_of_scalar_compactness,
    `KahlerRigidity.volume_growth_of_limit_alternative,
    `KahlerRigidity.second_rigidity_of_limit_alternative,
    `KahlerRigidity.Liu.ParallelComplexStructure.volume_growth,
    `KahlerRigidity.CheegerColding.second_rigidity_of_cheeger_colding,
    `KahlerRigidity.CheegerColding.euclidean_of_splitting,
    `KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_9_of_uniformization,
    `KahlerRigidity.Liu.ParallelComplexStructure.second_rigidity_of_uniformization,
    `KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_9_of_simply_connected_lift]

private def milestones : Array Name := #[
    `KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_6_paper,
    `KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_7_paper,
    `KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8_paper,
    `KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_9,
    `KahlerRigidity.Liu.ParallelComplexStructure.theorem_6_2_rank,
    `KahlerRigidity.Liu.ParallelComplexStructure.exists_universal_cover,
    `KahlerRigidity.Liu.ParallelComplexStructure.uniformization_of_maximal_volume_growth,
    `KahlerRigidity.Liu.ParallelComplexStructure.real_dimension_of_atlas,
    `KahlerRigidity.Liu.ParallelComplexStructure.orderBound_complete,
    `KahlerRigidity.Liu.ParallelComplexStructure.section_four_geometry,
    `KahlerRigidity.Liu.ParallelComplexStructure.dimension_at_infinity,
    `KahlerRigidity.Liu.ParallelComplexStructure.dimension_bound_via_functions,
    `KahlerRigidity.Liu.ParallelComplexStructure.lemma_4_1_and_4_3,
    `KahlerRigidity.Liu.ParallelComplexStructure.proper_coordinates_of_volume,
    `KahlerRigidity.Liu.ParallelComplexStructure.jet_control_of_volume,
    `KahlerRigidity.Liu.ParallelComplexStructure.local_euler_of_vector_solve,
    `KahlerRigidity.Liu.ParallelComplexStructure.uniformization_of_control_euler,
    `KahlerRigidity.KahlerFactor.corollary_3_2,
    `KahlerRigidity.KahlerFactor.Decomposition.theorem_3_1,
    `KahlerRigidity.KahlerFactor.Decomposition.residual_extremal,
    `KahlerRigidity.KahlerFactor.split_of_extremal,
    `KahlerRigidity.KahlerLift.theorem_3_3_by_translation,
    `CheegerColding.ricci_measured_compactness,
    `CheegerColding.BlowDown.AtInfinity.collapsed_dimension,
    `CheegerColding.ConePotential.vector_solve,
    `KahlerRigidity.PaperMixed.lemma_4_4,
    `KahlerRigidity.PaperMixed.lemma_4_5]

private abbrev Edges := Std.HashMap Name (Array Name)

private def reachable (g : Edges) (start : Name) : Std.HashMap Name Name := Id.run do
  let mut parent : Std.HashMap Name Name := {}
  let mut queue := #[start]
  let mut i : Nat := 0
  parent := parent.insert start start
  while i < queue.size do
    let n := queue[i]!
    i := i+1
    for next in g[n]?.getD #[] do
      if !parent.contains next then
        parent := parent.insert next n
        queue := queue.push next
  return parent

private def route (parent : Std.HashMap Name Name) (start goal : Name) : String := Id.run do
  let mut current := goal
  let mut path := [toString goal]
  for _ in [:parent.size] do
    if current == start then break
    current := parent[current]!
    path := toString current :: path
  return String.intercalate " -> " path

run_cmd do
  let env ← getEnv
  let kenv := env.toKernelEnv
  let mut project : Std.HashSet Name := {}
  let mut modules : Nat := 0
  let mut externalImports : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if projectModule m then
      modules := modules + 1
      for ci in data.constants do
        project := project.insert ci.name
    else
      for dep in data.imports do
        if projectModule dep.module then
          throwError "Unexpected dependency on project code via {m}"
      externalImports := externalImports + 1
  unless modules == 1166 do throwError "Wrong import set {modules}"
  for n in selected ++ conditional ++ milestones do
    unless project.contains n do throwError "Missing declaration {n}"
  let mut full : Edges := {}
  let mut body : Edges := {}
  let mut count : Nat := 0
  let mut defns : Nat := 0
  for n in project do
    let some ci := kenv.find? n | throwError "Missing kernel entry {n}"
    if ci.isAxiom then throwError "Local axiom {n}"
    if ci.isTheorem then count := count+1
    if ci.isDefinition then defns := defns+1
    let mut deps := #[]
    for dep in ci.getUsedConstantsAsSet do
      if project.contains dep then deps := deps.push dep
    full := full.insert n deps
    let mut core := #[]
    if let some e := ci.value? true then
      for dep in e.getUsedConstants do
        if project.contains dep then core := core.push dep
    body := body.insert n core
  logInfo m!"Modules {modules}, distinct project declarations {project.size}, theorems {count}, definitions {defns}."
  logInfo m!"No module among the {externalImports} other imports imports a project module."
  for n in conditional do
    logInfo m!"Conditional entry checked: {n}"
  for root in selected do
    let all := reachable full root
    let terms := reachable body root
    let mut bad : Array Name := #[]
    for n in conditional do
      if all.contains n then bad := bad.push n
    if !bad.isEmpty then throwError "Inspect {root} for older conditional references {bad}"
    let mut helpers : Nat := 0
    for (n,_) in all do
      let some c := kenv.find? n | throwError "Missing node {n}"
      if c.isPartial || c.isUnsafe then helpers := helpers + 1
    if helpers != 0 then throwError "Executable helpers reachable from {root}"
    let axs ← liftCoreM <| Lean.collectAxioms root
    for ax in axs do
      unless [`propext,`Quot.sound,`Classical.choice].contains ax do
        throwError "Nonstandard axiom {ax} via {root}"
    logInfo m!"OK {root} | type and value {all.size} | value {terms.size} | conditional 0 | axioms {axs}"
  let main := selected[0]!
  let paths := reachable body main
  for goal in milestones do
    unless paths.contains goal do throwError "Missing proof reference {goal}"
    logInfo m!"PATH {route paths main goal}"
  let uniform := reachable full `KahlerRigidity.Liu.ParallelComplexStructure.uniformization_of_maximal_volume_growth
  for n in #[`KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8_paper,
      `KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_9,
      `KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8,
      `KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8_via_compactness] do
    if uniform.contains n then throwError "Unexpected dependency of uniformization on {n}"
  logInfo m!"Verified {selected.size} roots against {conditional.size} conditional entries and traced {milestones.size} paths."
