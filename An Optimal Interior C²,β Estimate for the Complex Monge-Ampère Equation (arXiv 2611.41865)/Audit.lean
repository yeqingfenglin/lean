import InteriorRough
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Audit every project declaration, including private lemmas.
The two libraries and the entry point are checked together. -/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut distinctNames : NameSet := {}
  let mut base : Nat := 0
  let mut proof : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`PDEWeak).isPrefixOf m || (`InteriorCMA).isPrefixOf m || m == `InteriorRough then
      modules := modules + 1
      if (`PDEWeak).isPrefixOf m then proof := proof + 1
      if (`InteriorCMA).isPrefixOf m then base := base + 1
      for c in data.constants do
        declarations := declarations + 1
        distinctNames := distinctNames.insert c.name
        if c.isUnsafe || c.isPartial || c.isAxiom then
          throwError "Unexpected declaration {c.name} in {m}"
        let axs ← liftCoreM <| Lean.collectAxioms c.name
        for ax in axs do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{c.name} in {m} uses unexpected axiom {ax}"
  unless base == 65 && proof == 245 && modules == base + proof + 1 do
    throwError "Unexpected module counts {base}, {proof}, {modules}"
  logInfo m!"Checked {declarations} declaration entries with {distinctNames.toArray.size} distinct names across {modules} project modules."
  logInfo m!"Included {base} InteriorCMA modules, {proof} PDEWeak modules and InteriorRough."

/- Trace the local proof terms through both libraries. The traversal
includes constants referenced in the types and in the proof bodies.
External constants are recorded and not unfolded. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut project : Std.HashMap Name ConstantInfo := {}
  let mut high : NameSet := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`PDEWeak).isPrefixOf m || (`InteriorCMA).isPrefixOf m || m == `InteriorRough then
      let secondOrder := m.toString.startsWith "PDEWeak.LLZ" || m == `PDEWeak.LiLiZhang ||
        m == `PDEWeak.HolderConclusion || m == `PDEWeak.InteriorSmooth
      for c in data.constants do
        project := project.insert c.name c
        if secondOrder then high := high.insert c.name
  let uses (root : Name) : NameSet := Id.run do
    let mut seen : NameSet := ({} : NameSet).insert root
    let mut todo := #[root]
    for _ in [:project.size] do
      let some name := todo.back? | break
      todo := todo.pop
      let some ci := project[name]? | continue
      for d in ci.getUsedConstantsAsSet do
        if seen.contains d then continue
        seen := seen.insert d
        if project.contains d then todo := todo.push d
    return seen
  let gradient := uses ``PDEWeak.holder_arbitrary_from_BT
  for c in high do
    if gradient.contains c then throwError "The first-order iteration depends on {c}"
  if gradient.contains ``InteriorCMA.gradient_gain || gradient.contains ``InteriorCMA.interpolated_gradient then
    throwError "The gradient iteration took the weaker interpolation route."
  logInfo "The gradient iteration uses no declarations from HolderConclusion, LLZ*, LiLiZhang or InteriorSmooth."
  let checks : Array (Name × Array Name) := #[
    (``PDEWeak.proposition_3_1,
      #[``InteriorCMA.holder_local, ``InteriorCMA.two_scale]),
    (``PDEWeak.proposition_3_2,
      #[``InteriorCMA.holder_interior, ``InteriorCMA.weighted_absorption, ``InteriorCMA.two_scale]),
    (``PDEWeak.lemma_A_1_sup,
      #[``PDEWeak.lemma_A_1, ``PDEWeak.GreenGradient.green_gradient_uniform,
        ``PDEWeak.GreenGradient.sum_scales, ``InteriorCMA.Regularity.GG_commute,
        ``InteriorCMA.Regularity.GG_bounds]),
    (``PDEWeak.holder_from_BT,
      #[``InteriorCMA.Sharp.holder_iteration, ``InteriorCMA.Sharp.loss_step,
        ``PDEWeak.GreenGradient.green_gradient_uniform, ``InteriorCMA.holder_local,
        ``InteriorCMA.weighted_absorption]),
    (``PDEWeak.holder_arbitrary_from_BT,
      #[``InteriorCMA.Sharp.holder_iteration, ``InteriorCMA.Sharp.loss_step,
        ``InteriorCMA.sharp_gradient_gain, ``InteriorCMA.holder_green_error,
        ``PDEWeak.GreenGradient.green_gradient_uniform]),
    (``PDEWeak.interior_c11_theorem_1_2,
      #[``PDEWeak.btSolution_iff_determinant_density, ``PDEWeak.interior_c11_full_norm,
        ``PDEWeak.interior_c11_rough, ``PDEWeak.rough_real_hessian,
        ``PDEWeak.rough_laplacian_harnack, ``PDEWeak.BTSolution.mixed_data,
        ``PDEWeak.RoughMixed.correction, ``PDEWeak.RoughMixed.top_add,
        ``PDEWeak.RoughMixed.Subsolution.ellipsoid_lower, ``PDEWeak.RoughMixed.ellipsoid_limit,
        ``PDEWeak.RoughMixed.Subsolution.distribution, ``PDEWeak.RoughMixed.bounded_distribution,
        ``PDEWeak.BTSolution.mixed_distribution_of_root_integrable,
        ``PDEWeak.RoughMixed.green_test, ``PDEWeak.RoughMixed.trace_pair,
        ``PDEWeak.RoughMixed.green_dual, ``PDEWeak.RoughMixed.of_distribution,
        ``PDEWeak.RoughMixed.radial_integrable_of_green_le, ``PDEWeak.RoughMixed.average_distribution,
        ``PDEWeak.BTSolution.mixed_with_integrability, ``PDEWeak.RoughContact.Bounds.scales,
        ``PDEWeak.RoughContact.radius, ``PDEWeak.RoughContact.Bounds.unit,
        ``PDEWeak.RoughContact.touching_matrix, ``PDEWeak.RoughContact.trace_sandwich,
        ``PDEWeak.RoughContact.trace_upper, ``PDEWeak.RoughContact.at_contact,
        ``PDEWeak.RoughContact.scaled_cost, ``PDEWeak.RoughContact.Bounds.rescale,
        ``PDEWeak.RoughContact.Bounds.center,
        ``PDEWeak.RoughContact.laplacian_density_interior,
        ``PDEWeak.RoughContact.mass_zoom, ``PDEWeak.RoughContact.zoom_data,
        ``PDEWeak.rough_interior_laplacian, ``PDEWeak.rough_sobolev_matrix,
        ``PDEWeak.RoughPoisson.defect, ``PDEWeak.RoughPoisson.weak_entry,
        ``PDEWeak.RoughPoisson.harmonic_mean, ``PDEWeak.RoughPoisson.bmo,
        ``PDEWeak.RoughPoisson.moments, ``PDEWeak.RoughPoisson.interior_W2p,
        ``PDEWeak.RoughPoisson.W2p.normalized_radius,
        ``PDEWeak.RoughPoisson.W2p.real_approximation, ``PDEWeak.Rough.approx_tendsto_L2,
        ``PDEWeak.Rough.sobolev_mollification, ``PDEWeak.Rough.WeakComplexHessian.unique,
        ``PDEWeak.BTSolution.rough_matrix_Lp, ``PDEWeak.Rough.identify,
        ``PDEWeak.Rough.explicit_bounds, ``PDEWeak.Rough.MatrixApproximation.linearization,
        ``PDEWeak.Rough.MatrixApproximation.weak_error, ``PDEWeak.Rough.weak_linearization,
        ``PDEWeak.Rough.piola_integral, ``PDEWeak.Rough.BoundedLimit.tendsto_eLpNorm,
        ``PDEWeak.rough_harnack, ``PDEWeak.RoughHarnack.full,
        ``PDEWeak.RoughHarnack.quarter, ``PDEWeak.RoughHarnack.real_estimate,
        ``PDEWeak.RoughNewton.inner_bound, ``PDEWeak.RoughNewton.hessian_bound,
        ``PDEWeak.RoughNewton.weak_hessian_limit,
        ``PDEWeak.RoughNewton.Represents.green_limit,
        ``PDEWeak.RoughNewton.Represents.potential_limit,
        ``PDEWeak.RoughNewton.BoundedHessian.limit,
        ``PDEWeak.RoughNewton.hessian_from_newton,
        ``PDEWeak.RoughNewton.Represents.harmonic_on,
        ``PDEWeak.RoughNewton.Represents.fundamental_harmonic,
        ``PDEWeak.RoughNewton.harmonic_hessian,
        ``PDEWeak.RoughNewton.BoundedHessian.add_smooth,
        ``PDEWeak.RoughNewton.BoundedHessian.gradient,
        ``InteriorCMA.StrictComparison.lower_test, ``InteriorCMA.weighted_absorption,
        ``InteriorCMA.laplacian_density, ``InteriorCMA.integral_green_quotient_symm,
        ``InteriorCMA.Annuli.hessian_cutoffs, ``InteriorCMA.Annuli.annular_estimate,
        ``InteriorCMA.Annuli.telescoping]),
    (``PDEWeak.BTSolution.mixed_distribution,
      #[``PDEWeak.RoughMixed.perturbations, ``PDEWeak.RoughMixed.top_add,
        ``PDEWeak.RoughMixed.ellipsoid_limit, ``PDEWeak.RoughMixed.Subsolution.ellipsoid_lower,
        ``PDEWeak.RoughMixed.Subsolution.distribution, ``PDEWeak.RoughMixed.bounded_distribution]),
    (``PDEWeak.RoughContact.unitBallConstantDependence,
      #[``PDEWeak.RoughContact.Bounds.unit, ``PDEWeak.RoughContact.root_unit_sup,
        ``PDEWeak.RoughContact.representative_closed_le, ``PDEWeak.RoughContact.cost_power]),
    (``PDEWeak.Rough.MatrixApproximation.uncorrected,
      #[``PDEWeak.Rough.MatrixApproximation.weak_error,
        ``PDEWeak.Rough.MatrixApproximation.source_bounds,
        ``PDEWeak.Rough.MatrixApproximation.linearization]),
    (``PDEWeak.rough_real_matrix,
      #[``PDEWeak.rough_real_hessian, ``PDEWeak.RoughNewton.BoundedHessian.matrix]),
    (``PDEWeak.RoughContact.rough_green_lemma,
      #[``PDEWeak.RoughContact.determinantTraceMinimum, ``PDEWeak.RoughContact.green_psh,
        ``PDEWeak.RoughContact.Bounds.green_matrix]),
    (``PDEWeak.RoughContact.proposition_4_1,
      #[``PDEWeak.RoughContact.cost_power, ``PDEWeak.RoughContact.Bounds.unit,
        ``PDEWeak.RoughContact.le_open_sup]),
    (``PDEWeak.RoughContact.proposition_4_2,
      #[``PDEWeak.RoughContact.Bounds.rescale, ``PDEWeak.RoughContact.Bounds.large,
        ``PDEWeak.RoughContact.scaled_cost]),
    (``PDEWeak.RoughContact.proposition_4_3,
      #[``PDEWeak.RoughContact.origin, ``PDEWeak.RoughContact.small_scales,
        ``InteriorCMA.weighted_absorption, ``InteriorCMA.laplacian_density]),
    (``PDEWeak.BTSolution.rough_interior_W2p,
      #[``PDEWeak.rough_interior_laplacian, ``PDEWeak.RoughPoisson.hessianLp_of_laplacian,
        ``PDEWeak.RoughPoisson.moments, ``PDEWeak.RoughPoisson.defect]),
    (``PDEWeak.Rough.MatrixApproximation.ellipticity,
      #[``PDEWeak.Rough.cofactor_bounds, ``InteriorCMA.trace_floor]),
    (``PDEWeak.RoughNewton.fundamental_normalized_matrix_bound,
      #[``PDEWeak.RoughNewton.potential_hessian_bound,
        ``PDEWeak.RoughNewton.weak_hessian_limit,
        ``PDEWeak.RoughNewton.BoundedHessian.matrix]),
    (``PDEWeak.RoughNewton.fundamental_laplacian_matrix_bound,
      #[``PDEWeak.RoughNewton.laplacian_potential_bound,
        ``PDEWeak.RoughNewton.BoundedHessian.limit,
        ``PDEWeak.RoughNewton.BoundedHessian.matrix]),
    (``PDEWeak.RoughNewton.annularKernelEstimate,
      #[``PDEWeak.RoughNewton.fundamental_cancel,
        ``PDEWeak.RoughNewton.fundamental_hessian, ``InteriorCMA.Annuli.annular_estimate]),
    (``PDEWeak.RoughModel.logarithmic_example,
      #[``PDEWeak.RoughModel.solution_measure, ``PDEWeak.RoughModel.solution_initial,
        ``PDEWeak.RoughModel.root_lower, ``PDEWeak.RoughModel.model_c11,
        ``PDEWeak.RoughModel.density_seminorm_top, ``PDEWeak.RoughModel.root_seminorm_top,
        ``PDEWeak.RoughModel.solution_c2HolderNorm_top, ``PDEWeak.interior_c11_theorem_1_2]),
    (``PDEWeak.interior_c11_with_equation,
      #[``PDEWeak.interior_c11_theorem_1_2, ``PDEWeak.BTSolution.rough_hessian_identity,
        ``PDEWeak.rough_classical_ellipticity, ``PDEWeak.hessian_zoom,
        ``PDEWeak.RoughSobolev.LocalW2p.complex_entry, ``PDEWeak.RoughSobolev.LocalW2p.actual_entry,
        ``PDEWeak.Rough.WeakComplexHessian.unique, ``PDEWeak.Rough.MatrixApproximation.ellipticity]),
    (``PDEWeak.li_li_zhang_boundary_distance,
      #[``PDEWeak.ball_margin_iff_frontier_distance, ``PDEWeak.li_li_zhang_top_measure,
        ``PDEWeak.local_measure_iff_top_measure, ``PDEWeak.li_li_zhang_full_norm]),
    (``PDEWeak.li_li_zhang_full_norm,
      #[``PDEWeak.holder_arbitrary_from_BT, ``PDEWeak.llz_localization,
        ``KEBall.exists_smoothNear_dirichlet_prescribed_density, ``PDEWeak.Calabi.bochner,
        ``PDEWeak.Calabi.local_energy, ``PDEWeak.llz_initial, ``PDEWeak.llz_endpoint,
        ``PDEWeak.li_li_zhang_one]),
    (``PDEWeak.interior_c2beta_from_BT,
      #[``PDEWeak.interior_c2beta_of_li_li_zhang, ``PDEWeak.li_li_zhang_interior]),
    (``PDEWeak.interior_c2beta_full_norm,
      #[``PDEWeak.holder_from_BT, ``InteriorCMA.Sharp.holder_iteration,
        ``InteriorCMA.sharp_gradient_gain, ``PDEWeak.GreenGradient.sum_scales,
        ``PDEWeak.li_li_zhang_of_approx, ``PDEWeak.llz_calabi]),
    (``PDEWeak.interior_smooth,
      #[``PDEWeak.interior_c2beta_domain, ``PDEWeak.BTSolution.classical_at,
        ``KEBall.contDiffAt_infty_of_positive_determinant_smooth_density])]
  for (root, witnesses) in checks do
    let reached := uses root
    for witness in witnesses do
      unless reached.contains witness do
        throwError "{root} has no local proof path to {witness}"
    logInfo m!"Verified proof dependencies of {root} including {witnesses}."
  -- Check the order of the estimates and independence from the Hölder proof.
  let sectionThree := uses ``PDEWeak.holder_from_BT
  for c in #[``PDEWeak.holder_arbitrary_from_BT, ``InteriorCMA.interpolated_gradient,
            ``InteriorCMA.gradient_gain, ``InteriorCMA.holder_iteration] do
    if sectionThree.contains c then throwError "Unexpected alternative Section 3 step {c}"
  logInfo "Verified the geometric gradient iteration with the original density exponent."
  let rough := uses ``PDEWeak.interior_c11_theorem_1_2
  for c in #[``PDEWeak.interior_c11_from_BT, ``PDEWeak.interior_c2beta_from_BT,
            ``PDEWeak.li_li_zhang_full_norm, ``PDEWeak.li_li_zhang_interior,
            ``PDEWeak.holder_arbitrary_from_BT, ``InteriorCMA.quadratic_local,
            ``InteriorCMA.two_scale, ``InteriorCMA.Poisson.rect_from_harnack,
            ``InteriorCMA.Poisson.Rect, ``PDEWeak.interior_c11_with_equation,
            ``PDEWeak.BTSolution.rough_hessian_identity, ``PDEWeak.rough_classical_ellipticity,
            ``PDEWeak.BTSolution.rough_local_sobolev] do
    if rough.contains c then throwError "Unexpected dependency of Theorem 1.2 on {c}"
  let sobolev := uses ``PDEWeak.BTSolution.rough_interior_W2p
  for c in #[``PDEWeak.rough_harnack, ``PDEWeak.rough_real_hessian,
            ``PDEWeak.interior_c11_rough, ``PDEWeak.interior_c11_full_norm,
            ``PDEWeak.interior_c11_theorem_1_2] do
    if sobolev.contains c then throwError "The pre-linearization Sobolev estimate uses {c}"
  let mixed := uses ``PDEWeak.BTSolution.mixed_distribution
  for c in #[``PDEWeak.RoughMixed.of_distribution, ``PDEWeak.RoughMixed.green_test,
            ``PDEWeak.RoughMixed.green_dual, ``PDEWeak.BTSolution.mixed_with_integrability,
            ``PDEWeak.rough_interior_laplacian, ``PDEWeak.rough_harnack,
            ``PDEWeak.rough_real_hessian, ``PDEWeak.interior_c11_rough,
            ``PDEWeak.BTSolution.rough_matrix_Lp, ``PDEWeak.RoughPoisson.interior_W2p] do
    if mixed.contains c then throwError "The mixed inequality uses {c}"
  logInfo "Verified the independence of the rough estimate from the Hölder route and the order of the mixed, Sobolev and Hessian estimates."

#print axioms InteriorCMA.holder_iteration
#print axioms PDEWeak.BTSolution.strict_chart
#print axioms PDEWeak.BTSolution.mixed_continuous
#print axioms PDEWeak.BTSolution.green_determinant
#print axioms PDEWeak.holder_arbitrary_from_BT
#print axioms PDEWeak.interior_c2beta_of_li_li_zhang
#print PDEWeak.C2BetaBound
#print PDEWeak.LiLiZhangInterior

#print axioms PDEWeak.Calabi.bochner
#print axioms PDEWeak.Calabi.local_energy
#print axioms PDEWeak.llz_calabi
#print axioms PDEWeak.llz_gradient
#print axioms PDEWeak.llz_prepare
#print axioms PDEWeak.llz_solve
#print axioms PDEWeak.llz_reference_quantitative
#print axioms PDEWeak.llz_trace
#print axioms PDEWeak.llz_localization
#print axioms PDEWeak.llz_approximation
#print axioms PDEWeak.llz_initial
#print axioms PDEWeak.llz_endpoint
#print axioms PDEWeak.li_li_zhang_one
#print axioms PDEWeak.li_li_zhang_interior
#print axioms PDEWeak.li_li_zhang_domain
#print axioms PDEWeak.li_li_zhang_theorem_1_2
#print axioms PDEWeak.interior_c2beta_from_BT
#print axioms PDEWeak.interior_c2beta_domain

#print PDEWeak.BTSolution
#print PDEWeak.InteriorData
#print PDEWeak.DomainEstimate
#print PDEWeak.LLZCalabi
#print PDEWeak.LLZApproximation
#check PDEWeak.llz_calabi
#check PDEWeak.llz_approximation
#check PDEWeak.li_li_zhang_interior
#check PDEWeak.li_li_zhang_domain
#check PDEWeak.li_li_zhang_theorem_1_2
#check PDEWeak.interior_c2beta_from_BT
#check PDEWeak.interior_c2beta_domain

#print axioms PDEWeak.locally_bounded_psh
#print axioms PDEWeak.local_measure_iff_top_measure
#print axioms PDEWeak.li_li_zhang_top_measure
#print axioms PDEWeak.ball_margin_iff_frontier_distance
#print axioms PDEWeak.li_li_zhang_boundary_distance
#check PDEWeak.local_measure_iff_top_measure
#check PDEWeak.li_li_zhang_top_measure
#check PDEWeak.ball_margin_iff_frontier_distance
#check PDEWeak.li_li_zhang_boundary_distance
#print axioms PDEWeak.BTSolution.classical_at
#print axioms PDEWeak.C2BetaBound.full_norm
#print axioms PDEWeak.InteriorData.of_full_norm
#print axioms PDEWeak.li_li_zhang_full_norm
#print axioms PDEWeak.li_li_zhang_on_compact
#print axioms PDEWeak.interior_c2beta_full_norm
#print axioms PDEWeak.DomainEstimate.near
#print axioms PDEWeak.li_li_zhang_local
#print axioms PDEWeak.BTSolution.smooth_at_of_holder
#print axioms PDEWeak.interior_smooth_local
#print axioms PDEWeak.interior_smooth

#print PDEWeak.determinantMeasure
#print PshLines.FirstPass.MongeAmpere.IsLocalBedfordTaylorMeasure
#print InteriorCMA.GradientBound
#print PDEWeak.supNormOn
#print PDEWeak.holderSeminormOn
#print PDEWeak.c0HolderNorm
#print PDEWeak.c1HolderNorm
#print PDEWeak.c2HolderNorm
#check PDEWeak.li_li_zhang_full_norm
#check PDEWeak.li_li_zhang_on_compact
#check PDEWeak.li_li_zhang_local
#check PDEWeak.interior_c2beta_full_norm
#check PDEWeak.interior_smooth_local
#check PDEWeak.interior_smooth

/- Rough-density theorem, its main intermediate results and the example. -/
#print axioms PDEWeak.interior_c11_theorem_1_2
#print axioms PDEWeak.BTSolution.mixed_distribution
#print axioms PDEWeak.RoughContact.rough_green_lemma
#print axioms PDEWeak.RoughContact.proposition_4_1
#print axioms PDEWeak.RoughContact.proposition_4_2
#print axioms PDEWeak.RoughContact.proposition_4_3
#print axioms PDEWeak.BTSolution.rough_interior_W2p
#print axioms PDEWeak.Rough.MatrixApproximation.ellipticity
#print axioms PDEWeak.RoughNewton.fundamental_normalized_matrix_bound
#print axioms PDEWeak.RoughNewton.fundamental_laplacian_matrix_bound
#print axioms PDEWeak.RoughNewton.annularKernelEstimate
#print axioms PDEWeak.RoughModel.logarithmic_example
#print axioms PDEWeak.interior_c11_full_norm
#print axioms PDEWeak.btSolution_iff_determinant_density
#print axioms PDEWeak.rough_laplacian_harnack
#print axioms PDEWeak.rough_real_hessian
#print axioms PDEWeak.interior_rough_sobolev
#print axioms PDEWeak.BTSolution.mixed_ae
#print axioms PDEWeak.RoughNewton.fundamental_solution_at
#print axioms PDEWeak.RoughNewton.Represents.fundamental_limit
#print axioms PDEWeak.RoughNewton.Represents.harmonic_on
#print axioms PDEWeak.RoughNewton.BoundedHessian.gradient
#print axioms PDEWeak.RoughNewton.fundamental_dyadic
#print axioms PDEWeak.RoughNewton.fundamental_principal_value
#print axioms PDEWeak.Rough.MatrixApproximation.linearization
#print axioms PDEWeak.Rough.MatrixApproximation.weak_error
#print axioms PDEWeak.RoughModel.solution_initial
#print axioms PDEWeak.RoughMixed.Subsolution.distribution
#print axioms PDEWeak.RoughMixed.bounded_distribution
#print axioms PDEWeak.RoughMixed.ellipsoid_limit
#print axioms PDEWeak.RoughMixed.radial_integrable_of_green_le
#print axioms PDEWeak.BTSolution.mixed_with_integrability
#print axioms PDEWeak.RoughMixed.of_distribution
#print axioms PDEWeak.RoughMixed.average_distribution
#print axioms PDEWeak.RoughContact.representative_closed_le
#print axioms PDEWeak.RoughContact.unitBallConstantDependence
#print axioms PDEWeak.RoughContact.proposition_4_1_sup
#print axioms PDEWeak.Rough.MatrixApproximation.source_bounds
#print axioms PDEWeak.Rough.MatrixApproximation.uncorrected
#print axioms PDEWeak.rough_real_matrix
#print axioms PDEWeak.RoughSobolev.LocalW2p.actual_entry
#print axioms PDEWeak.RoughSobolev.LocalW2p.complex_entry
#print axioms PDEWeak.rough_classical_ellipticity
#print axioms PDEWeak.BTSolution.rough_hessian_identity
#print axioms PDEWeak.interior_c11_with_equation
#print PDEWeak.HasDeterminantDensity
#print InteriorCMA.root
#print InteriorCMA.Density.Lower
#print InteriorCMA.LaplacianDensity
#print PDEWeak.RoughNewton.BoundedHessian
#print PDEWeak.RoughPoisson.W2p
#check PDEWeak.interior_c11_theorem_1_2
#check PDEWeak.interior_c11_full_norm
#check PDEWeak.RoughContact.proposition_4_3
#check PDEWeak.BTSolution.rough_interior_W2p
#check PDEWeak.rough_real_hessian
#check PDEWeak.BTSolution.mixed_distribution
#check PDEWeak.interior_rough_sobolev
#check PDEWeak.RoughModel.logarithmic_example
#check PDEWeak.BTSolution.mixed_with_integrability
#check PDEWeak.RoughContact.unitBallConstantDependence
#check PDEWeak.Rough.MatrixApproximation.uncorrected
#check PDEWeak.rough_real_matrix
#check PDEWeak.interior_c11_with_equation
#check PDEWeak.BTSolution.rough_hessian_identity

#print axioms PDEWeak.proposition_3_1
#print axioms PDEWeak.proposition_3_2
#print axioms PDEWeak.lemma_A_1
#print axioms PDEWeak.lemma_A_1_sup
#print axioms PDEWeak.GreenGradient.green_gradient_uniform
#print axioms InteriorCMA.sharp_gradient_gain
#print axioms InteriorCMA.Sharp.holder_iteration
