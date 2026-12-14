# Cheeger–Colding theory in Lean

**General almost splitting and the splitting theorem for Ricci limits remain open in this project.** The 68 modules cover pointed compactness, metric tangents, excess estimates, segment and Poincaré inequalities, calibrated lines, harmonic approximation and conditional product estimates.

## What remains unfinished

1. **From harmonic approximation to splitting.** Prove that the averaged gradient defect and Hessian energy become small. The [weighted Bochner estimate](CheegerColding/HarmonicHessian.lean) still needs control of the cutoff error. Use good segments to obtain almost affine behavior and the required squared-distance estimate, or prove limit splitting independently.
2. **Remove the splitting hypotheses.** [`PointedLimit.splitting_of_distance_estimate`](CheegerColding/SplittingReduction.lean) assumes a uniform approximate translation estimate. [`almost_splitting_of_limit_splitting`](CheegerColding/AlmostSplittingReduction.lean) assumes that every relevant pointed limit with a line through its basepoint splits. The finite-scale translation estimate and an unconditional limit splitting proof are both missing. The existence of a calibrated line through each point alone does not prove a product isometry.
3. **Volume and cones.** Develop the general theory of renormalized limit measures and prove noncollapsed volume convergence, volume rigidity and the relevant cone theorems. [Existence of a metric tangent](CheegerColding/TangentExistence.lean) alone gives no cone structure.
4. **Regularity and structure.** Establish the general results on regular points, singular strata, dimension bounds, rectifiability and analysis on the limit spaces. See the [proof guide](ProofGuide.md) for the precise scope.

## Scope and related work

This package builds independently. The [rigidity project](../The%20rigidity%20of%20dimension%20estimate%20for%20holomorphic%20functions%20on%20K%C3%A4hler%20manifolds%20%28arXiv%202510.14371%29/) contains the separate `KahlerRigidity.CheegerColding` modules for Euclidean blow-downs, holomorphic limits and the dimension threshold. Its fixed-ball proof of Theorem 1.8 avoids the unsolved splitting step. The [Gang Liu project](../Uniformization%20under%20maximal%20volume%20growth%20%28Gang%20Liu%2C%20arXiv%201606.08958%29/) concerns global holomorphic coordinates under maximal volume growth.

The source manifolds may vary. They are complete and connected with real dimension `m + 1` and Ricci curvature bounded below by `-m k²` times the metric. The main sequence theorems allow collapse. The calibrated-line, harmonic height, gradient, harmonic Busemann and distance-estimate splitting results assume `m ≥ 1` (real dimension at least two). The excess estimates have the dimension restrictions listed below.

## Entry points

| Result | Lean declaration | Key hypotheses |
| --- | --- | --- |
| Pointed Gromov compactness | `ricci_compactness` | Bounded sequence of curvature parameters |
| Same-radius closed balls | `PointedLimit.ricci_ghDist_tendsto` | Proper limit, radius positive |
| Metric tangents | `PointedLimit.exists_tangent` | Proper limit, bounded curvature parameters |
| Lines in tangents | `TangentAt.line_of_between` | A proper tangent at an interior point of a minimizing segment |
| Relative volume growth | `volume_growth` | Local Ricci bound on the outer ball |
| Segment inequality | `segment_inequality` | Continuous nonnegative integrand, local Ricci bound on the triple ball |
| Good segments for a finite family | `exists_good_segment_family` | A strict smallness bound for the sum of the integrals |
| Two-point integral oscillation | `poincare_pair_power` | Smooth functions, natural exponents |
| Abresch–Gromoll estimate | `abresch_gromoll` | Nonnegative Ricci, real dimension at least three |
| Excess in a limit | `PointedLimit.abresch_gromoll` | Curvature error tends to zero, source dimension at least three |
| Uniform small excess | `small_excess` | Real dimension at least two, long nearly minimizing segment |
| Lines through all points | `PointedLimit.line_through` | Proper limit with a line, curvature error tends to zero |
| Harmonic replacement | `RicciModel.exists_harmonic_height` | Long poles, small curvature on the scale of the ball |
| Uniform harmonic approximation | `uniform_harmonic_approximation` | Thresholds uniform across all sources of the specified dimension |
| Harmonic Busemann approximation | `PointedLimit.harmonic_busemann` | A line in the limit, curvature error tends to zero |
| Existence of a line from distant poles | `PointedLimit.line_of_distant_poles` | Geodesic sources and a proper limit, vanishing basepoint excess |
| Weighted Hessian estimate | `local_harmonic_hessian_estimate` | Harmonicity and Ricci bound on an open neighborhood of the cutoff support |
| Conditional almost splitting | `almost_splitting_of_limit_splitting` | Global splitting for limits containing a line |
| Conditional product estimate | `product_ghDist_le` | Proper space, 1-Lipschitz $b$ with $b(p)=0$, $R,\varepsilon\ge 0$ and `HasApproxTranslations` at that scale |
| Conditional limit splitting | `PointedLimit.splitting_of_distance_estimate` | A finite-scale translation estimate on the sources |

Names above are in the `CheegerColding` namespace. See [ProofGuide.md](ProofGuide.md)
for the formulas, proof dependencies and open steps. The audit checks
axiom dependencies, so explicit theorem hypotheses must still be read
in the source. In particular the three conditional statements marked in the table do not establish splitting for Ricci limits.

## Reproducing the checks

Lean 4.33.1, mathlib and PoincareConjecture are pinned by the toolchain
and manifest. From the package root run

```sh
lake build
lake env lean -j1 Audit.lean
```

The full dependency graph includes the elliptic regularity library and
can require substantial memory. A cold build can take much longer than
an incremental build. The source distribution omits local build products
and dependency caches. The root imports every local module. The audit
walks all declarations of those modules, including private and generated
ones, and fails on a transitive dependency outside `propext`,
`Classical.choice` and `Quot.sound`. The recorded check is in
[Verification.txt](Verification.txt).

## Provenance

This project reuses the external [PoincareLib](https://github.com/frenzymath/PoincareConjecture/tree/62db01af9388dc1d9b56b66d6674f4c09b2318a2/PoincareLib)
geometry and analysis libraries. The source headers identify adaptations.
The original license and notice are in [licenses](licenses).
The radial change of variables and some of the metric arguments also
reuse work from the local Kähler geometry project. This package has no
import from that project.

This development was produced with AI assistance.
