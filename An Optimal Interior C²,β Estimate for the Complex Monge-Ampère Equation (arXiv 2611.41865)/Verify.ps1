# Run all project checks with a low memory footprint. Requires PowerShell 7.
[CmdletBinding()]
param([switch]$InsideLake)

$ErrorActionPreference = 'Stop'
$previousThreads = $env:LEAN_NUM_THREADS
Push-Location -LiteralPath $PSScriptRoot
try {
  $env:LEAN_NUM_THREADS = '1'
  if (!$InsideLake) {
    New-Item -ItemType Directory -Path '.lake' -Force | Out-Null
    lake build *> .lake/InteriorBuildCheck.log
    if ($LASTEXITCODE -ne 0) {
      Get-Content -LiteralPath .lake/InteriorBuildCheck.log -Tail 32
      throw 'Lake build failed. See .lake/InteriorBuildCheck.log for the full output.'
    }
    # Resolve the toolchain and all external packages only once for the checks.
    $shell = (Get-Process -Id $PID).Path
    lake env $shell -NoLogo -NoProfile -NonInteractive -File $PSCommandPath -InsideLake
    if ($LASTEXITCODE -ne 0) { throw 'Project verification failed.' }
    return
  }
  $build = Get-Content -LiteralPath .lake/InteriorBuildCheck.log -Tail 1
  Write-Output $build
  $audit = @(lean -j1 Audit.lean)
  if ($LASTEXITCODE -ne 0) { $audit; throw 'Axiom or dependency check failed.' }
  Write-Output $audit[0]
  $replay = @(lean -j1 --run Replay.lean)
  if ($LASTEXITCODE -ne 0) { $replay; throw 'Kernel replay failed.' }
  Write-Output $replay
  $example = @(lean -j1 Example.lean)
  if ($LASTEXITCODE -ne 0) { $example; throw 'Example failed.' }
  $boundary = @(lean -j1 BoundaryExample.lean)
  if ($LASTEXITCODE -ne 0) { $boundary; throw 'Boundary example failed.' }
  $holder = @(lean -j1 Theorem11.lean)
  if ($LASTEXITCODE -ne 0) { $holder; throw 'Theorem 1.1 or Corollary 1.1 statement check failed.' }
  $paper = @(lean -j1 Theorem12.lean)
  if ($LASTEXITCODE -ne 0) { $paper; throw 'Theorem 1.2 statement check failed.' }
  if ($audit[0] -notmatch '^Checked (\d+) declaration entries with (\d+) distinct names across (\d+) project modules\.$') {
    throw 'Unexpected audit output.'
  }
  $entries = [int]$Matches[1]
  $declarations = [int]$Matches[2]
  $modules = [int]$Matches[3]
  $repeats = $entries - $declarations
  if ($replay -notcontains "Kernel replay passed for $declarations distinct declarations across $modules project modules." -or
      $replay -notcontains "Checked $entries declaration entries including $repeats identical generated copies.") {
    throw 'Audit and replay do not cover the same declarations.'
  }
  $record = @($audit[0], $audit[1]) + $replay + @($build) + $example + $boundary + $holder + $paper + $audit[2..($audit.Count-1)]
  if ($record -match '\bsorryAx\b|uses .sorry.|error:') {throw 'Unexpected diagnostic in verification output.'}
  foreach ($name in @(
      'PDEWeak.proposition_3_1',
      'PDEWeak.proposition_3_2',
      'PDEWeak.lemma_A_1',
      'PDEWeak.lemma_A_1_sup',
      'PDEWeak.GreenGradient.green_gradient_uniform',
      'InteriorCMA.sharp_gradient_gain',
      'InteriorCMA.Sharp.holder_iteration',
      'InteriorExample.quadratic','BoundaryExample.interior_only',
      'BoundaryExample.no_global_bound','BoundaryExample.second_derivative','PDEWeak.li_li_zhang_theorem_1_2',
      'PDEWeak.li_li_zhang_top_measure','PDEWeak.li_li_zhang_boundary_distance',
      'PDEWeak.li_li_zhang_full_norm','PDEWeak.li_li_zhang_on_compact','PDEWeak.li_li_zhang_local',
      'PDEWeak.interior_c2beta_full_norm','PDEWeak.interior_smooth',
      'PaperExample.theorem_1_1', 'PaperExample.corollary_1_1',
      'PaperExample.theorem_1_2', 'PDEWeak.interior_c11_theorem_1_2',
      'PDEWeak.BTSolution.mixed_distribution', 'PDEWeak.RoughContact.rough_green_lemma',
      'PDEWeak.RoughContact.proposition_4_1', 'PDEWeak.RoughContact.proposition_4_2',
      'PDEWeak.RoughContact.proposition_4_3', 'PDEWeak.BTSolution.rough_interior_W2p',
      'PDEWeak.Rough.MatrixApproximation.ellipticity', 'PDEWeak.RoughNewton.fundamental_normalized_matrix_bound',
      'PDEWeak.RoughNewton.fundamental_laplacian_matrix_bound', 'PDEWeak.RoughNewton.annularKernelEstimate',
      'PDEWeak.RoughModel.logarithmic_example', 'PDEWeak.interior_c11_full_norm',
      'PDEWeak.btSolution_iff_determinant_density', 'PDEWeak.rough_laplacian_harnack',
      'PDEWeak.rough_real_hessian', 'PDEWeak.interior_rough_sobolev',
      'PDEWeak.BTSolution.mixed_ae', 'PDEWeak.RoughNewton.fundamental_solution_at',
      'PDEWeak.RoughNewton.Represents.fundamental_limit', 'PDEWeak.RoughNewton.Represents.harmonic_on',
      'PDEWeak.RoughNewton.BoundedHessian.gradient', 'PDEWeak.RoughNewton.fundamental_dyadic',
      'PDEWeak.RoughNewton.fundamental_principal_value', 'PDEWeak.Rough.MatrixApproximation.linearization',
      'PDEWeak.Rough.MatrixApproximation.weak_error', 'PDEWeak.RoughModel.solution_initial',
      'PDEWeak.RoughMixed.Subsolution.distribution', 'PDEWeak.RoughMixed.bounded_distribution',
      'PDEWeak.RoughMixed.ellipsoid_limit', 'PDEWeak.RoughMixed.radial_integrable_of_green_le',
      'PDEWeak.BTSolution.mixed_with_integrability', 'PDEWeak.RoughMixed.of_distribution',
      'PDEWeak.RoughMixed.average_distribution', 'PDEWeak.RoughContact.representative_closed_le',
      'PDEWeak.RoughContact.unitBallConstantDependence', 'PDEWeak.RoughContact.proposition_4_1_sup',
      'PDEWeak.Rough.MatrixApproximation.source_bounds', 'PDEWeak.Rough.MatrixApproximation.uncorrected',
      'PDEWeak.rough_real_matrix', 'PDEWeak.RoughSobolev.LocalW2p.actual_entry',
      'PDEWeak.RoughSobolev.LocalW2p.complex_entry', 'PDEWeak.rough_classical_ellipticity',
      'PDEWeak.BTSolution.rough_hessian_identity', 'PDEWeak.interior_c11_with_equation')) {
    if ($record -notcontains "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]") {
      throw "Could not verify the recorded axiom list for $name."
    }
  }
  $record | Set-Content -LiteralPath 'Verification.txt' -Encoding utf8
  Write-Output $example
  Write-Output $boundary[2]
  Write-Output $holder[0..1]
  Write-Output $paper[0]
} finally {
  $env:LEAN_NUM_THREADS = $previousThreads
  Pop-Location
}
