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
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`KahlerRigidity).isPrefixOf m then
      modules := modules + 1
      decls := decls + data.constants.size
      if (`KahlerRigidity.CheegerColding).isPrefixOf m then
        geo := geo + 1
        geoDecls := geoDecls + data.constants.size
      for c in data.constants do
        for ax in (← liftCoreM <| Lean.collectAxioms c.name) do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{m} declaration {c.name} depends on {ax}"
  unless modules == 154 && geo == 93 do
    throwError "Unexpected import counts {modules} and {geo}"
  logInfo m!"Checked {decls} declarations across {modules} local modules."
  logInfo m!"KahlerRigidity.CheegerColding contains {geoDecls} declarations across {geo} modules."
  logInfo "Allowed axioms are propext, Classical.choice and Quot.sound."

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
