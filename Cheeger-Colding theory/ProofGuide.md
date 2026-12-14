# Proof guide and remaining work

## Conventions

The real dimension is `m + 1` in the limit theorems and `n` in the
transport and segment theorems. A source `RicciModel m k X` carries a
connected smooth manifold, a Riemannian metric, Levi-Civita data,
metric completeness, agreement with the given metric distance,
`k ≥ 0` and the tensor inequality

    Ric(v,v) ≥ −m k² g(v,v).

The model has no fields for doubling, segments, harmonic functions,
convergence or splitting. `PointedLimit o X p` gives sampling maps from
the limit to the sources. They preserve marked points and have vanishing
distortion and asymptotically dense images on every bounded ball.
`PointedLimit.iff_ballCorrespondence_of_sources` proves equivalence with
center-preserving correspondences of all same-radius closed balls for
proper limits of geodesic spaces. For proper sources the comparisons also imply convergence
of the actual compact-ball Gromov–Hausdorff distances in mathlib.

## Transport, compactness and blow-ups

1. `RadialJacobian` removes terminal minimizing vectors in an exponential
   chart. Hyperbolic model estimates bound the Cartesian density at
   a vector by its value at the contracted vector times exp(kL)^(n−1).
   `ExponentialVolume`, `Dilation`, `RadialTransport` and `RicciTransport`
   then give a plan from any measurable subset of B(z,L) to its radial
   contraction with time t in (0,1]. The second marginal is bounded
   by exp(kL)^(n−1) t^(−n) times volume restricted to B(z,L).
2. `VolumeGrowth` applies the plan to the full ball with t = r/L.
   The resulting relative volume bound is sufficient for packing. There
   is no division by a fixed lower bound on the unit-ball volume.
   `Packing` uses disjoint small balls and a finite greedy construction.
3. `MetricExtractionModel` takes a subsequential limit of the distance
   matrices on a countable family of labeled nets. The separated
   completion gives the limiting metric space. The next two extraction
   modules construct sampling maps and prove properness. Combining
   these steps gives `ricci_compactness`.
4. `TangentPacking` transfers finite packings to the limit and controls
   them uniformly under all rescalings by radii in (0,1]. In
   `TangentExistence` every vanishing sequence of such radii admits
   a subsequence realizing a proper metric tangent. `TangentAt` records
   precisely this convergence. It contains no metric cone structure.
5. `LimitEmbedding` realizes an arbitrary limiting configuration in
   a proper pointed limit by compactness of a product of closed balls.
   `LimitLine` uses the excess at the marked point as the distortion
   bound for the union of two minimizing legs. In `TangentLine` an
   interior point of a minimizing segment yields a complete line
   through the vertex of every proper tangent.

## Segment inequality

The theorem `segment_inequality` assumes a Ricci bound on B(o,3R).
For measurable A,B in B(o,R) and continuous nonnegative extended-real
F it bounds the double integral of the arclength integral of F by

    R (vol A + vol B) 2^n exp(2kR)^(n−1) ∫_{B(o,3R)} F.

* `SegmentMinimum` takes the infimum of F over points at the prescribed
  fraction of a minimizing segment. Its lower semicontinuity avoids the
  need for a jointly measurable choice of geodesics.
* `SegmentUnique` proves that for every first endpoint, outside a null
  set of second endpoints, all interior interpolation points are unique
  simultaneously. The proof uses a minimizing extension beyond the
  second endpoint, the no-corner property and uniqueness for smooth
  geodesics. `ae_segmentIntegral_eq` identifies the integrand with the
  usual arclength integral along any minimizing segment parametrized
  at constant speed.
* `SegmentTransport` bounds the second half by radial contraction from
  the first endpoint. `SegmentFubini` reverses the first half and
  interchanges the integrals. The segment length bound is 2R.
* `SegmentSelection` selects good endpoints for a finite family by
  applying the inequality to the sum. `SegmentDerivative` integrates
  the gradient along segments. Jensen's inequality and the parameter-time
  form of the segment bound give `poincare_pair_power` for smooth u

      ∫_{B_R × B_R} |u(x) − u(y)|^p
        ≤ (2R)^p vol(B_R) 2^n exp(2kR)^(n−1) ∫_{B_{3R}} |∇u|^p.

## Excess and lines

Write E(x) = d(a,x) + d(b,x) − d(a,b). The proof in `DistanceSupport`
uses smooth supports with arbitrarily small Laplacian error. On an
annulus c < t < R the comparison profile is

    P(t) = 2 B R^(j+2) / t^j + B t².

The contact argument handles the three distance functions even at cut
points. For nonnegative Ricci curvature take j = m−1. For a point y
between the poles, set s = min(d(a,x), d(b,x)) and h = d(x,y).
In real dimension m+1 ≥ 3, `abresch_gromoll_power` gives

    E(x)^m s ≤ 8^m h^(m+1).

The closed power form includes s = 0. The proof uses the triangle
inequality when s ≤ 4h. Otherwise it takes R = 6h/5, B = 2/s and
c = E(x)/4. `LimitExcess` preserves the constant on limits with kᵢ → 0
by absorbing the curvature error in the strict trace inequality on
each fixed annulus. It allows E(yᵢ) → 0. The points yᵢ need not lie on
segments in the approximating spaces. `SegmentHeight` proves the distance
to a selected segment version and the first-order vanishing at its
interior points.

For real dimension at least two, `small_excess` instead takes j = m.
Given R and ε, it produces δ and L before quantifying over the manifold.
If k ≤ δ, both poles have distance at least L from o, and E(o) < δ,
then E < ε throughout the closed R-ball. In a limit with kᵢ → 0 this
forces the two Busemann functions of an isometric line to sum to zero.
If the limit is proper and contains a line, every point lies on a complete
calibrated line. A single diagonal
choice of moving poles in `ricci_line_poles` works on all bounded balls,
including when the line misses the basepoint.

## Harmonic approximations

The harmonic height, gradient and harmonic Busemann estimates assume
`m ≥ 1`. The following route avoids a boundary regularity assumption on metric
spheres.

* `HarmonicDomain` places a smooth domain between a closed half-ball
  and the open working ball using an exterior point. Such a point is
  supplied by a remote pole. `HarmonicDomainApprox` approximates the
  continuous boundary data by smooth compactly supported functions.
* `HarmonicExistencePoincare` proves a Dirichlet Poincaré inequality
  on a relatively compact open set whose closure has nonempty
  complement. This is separate from the quantitative two-point
  estimates above. `HarmonicExistenceBoundary` and
  `HarmonicExistenceRegularity` supply regularity for the weak
  correction. The resulting theorem `exists_harmonic_smooth_data`
  matches smooth compactly supported data on the complement of the smooth
  domain, assuming the closure has nonempty complement. `exists_harmonic_approx` allows an
  arbitrarily small positive boundary error for continuous data.
* The two pole distances and an exponential barrier give, for poles
  at distance at least L ≥ 4R from o and kR ≤ 1,

      |h(x) − (d(o,a) − d(x,a))|
        ≤ τ + E(x) + C(m) R² (1/L + k)

  on the closed ball of radius R/2. Here τ is the boundary tolerance,
  C(m) = (2m+2) exp(4(2m+2)), and h is smooth and harmonic on the
  open half-ball. The Dirichlet problem is solved on the larger
  auxiliary domain.
* `harmonic_gradient_estimate` gives an interior bound for a harmonic
  function bounded by M in absolute value on B(o,R)

      |∇h|² ≤ 16(4m+24) (R^(−2) + k²) M²    on the closed half-ball.

  The cutoff is constant near the center. A smooth lower support suffices
  at a contact point of the cutoff on the cut locus.
* `uniform_harmonic_approximation` chooses thresholds before the source
  manifold, using only m, R and ε. If the two poles are sufficiently
  remote, curvature error and basepoint excess sufficiently small,
  the normalized distance coordinate has a harmonic approximation with
  error < ε throughout the closed R-ball and a dimension-only gradient
  bound on the closed half-ball.
* `PointedLimit.harmonic_busemann` uses one diagonal sequence of
  continuous functions on the sources. On each fixed ball they
  eventually solve the classical harmonic equation, with squared
  gradient bounded by 128(4m+24). Their values on the samples converge
  uniformly on compact sets to b(x) − b(o), where
  b(x) = supₜ (t − d(x,γ(t))).

The last bound is a uniform interior estimate. It does not prove that
the gradient norm tends to one, or that the Hessian tends to zero.

## Weighted Hessian estimate

`local_harmonic_hessian_estimate` holds for u smooth and harmonic on
an open set containing the support of a smooth, compactly supported,
nonnegative cutoff χ. On this set assume Ric ≥ −m k² g. Writing
E = |∇u|², the conclusion is

    2 ∫ χ |Hess u|² ≤ ∫ (E−1) Δχ + 2 m k² ∫ χ E.

The global smooth version uses the Bochner identity and Green symmetry.
For the local theorem a second cutoff equals one near the support of χ
and vanishes on a neighborhood of the complement of the open domain.
Locality preserves the Hessian and gradient terms. The support of Δχ
is contained in that of χ. To deduce small Hessian energy one still needs
control of the first integral on the right, uniform in the manifolds.

## What is conditional in splitting

For a coordinate b and displacement t the key identity is

    b(u) = b(x)+t,
    d(u,y)² = d(x,y)² + 2t (b(x)−b(y)) + t².

The point u must work simultaneously for every test point y.
`HasTranslations` requires this identity globally.
`HasApproxTranslations` requires both errors to be at most ε for x in
the R-ball, |t| ≤ R and y in the 2R-ball. These are explicit hypotheses.

* `Product` constructs the isometry to the Euclidean metric product
  of the real line and the zero level if the global identity holds.
  `ProductApprox` uses a compact slab of width √ε + ε, shortens
  displacements near the boundary, and bounds the distortion of a
  same-radius ball correspondence. `ProductGH` proves the bound on
  the Gromov–Hausdorff distance, half the distortion bound.
* `SplittingReduction` shows how a uniform approximate translation
  estimate for the normalized distance functions z ↦ d(pᵢ,a) − d(z,a)
  on the smooth sources would imply exact product splitting of the
  pointed limit for m ≥ 1. The estimate is an argument of
  `PointedLimit.splitting_of_distance_estimate`.
* `almost_splitting_of_limit_splitting` proves the compactness step
  in the other direction. If every such limit with a marked line
  splits, a contradiction sequence supplies a uniform finite-scale
  almost product statement with pointed closed-ball distortion ≤ ε.
  This uses `ricci_compactness` and `PointedLimit.line_of_distant_poles`.
  The required uniform translation estimate remains open.

## Remaining program

1. Prove small averaged gradient defect and Hessian energy for the
   harmonic heights. Use the segment inequality and good segments to
   obtain almost affine behavior, then prove the squared-distance
   comparison or an independent limit splitting argument.
2. Develop renormalized limit measures, their convergence and the
   noncollapsed volume convergence theorem. Establish volume rigidity,
   almost volume cones and metric cone structure under the appropriate
   hypotheses. General metric tangents must not be presumed conical.
3. Prove regular set and singular stratum theorems, the noncollapsed
   dimension estimates, and the measure-theoretic decomposition and
   rectifiability results in the general case. The analytic theory
   of limit spaces and its applications need separate proofs.

## References defining the scope

* J. Cheeger and T. H. Colding, [Lower bounds on Ricci curvature and the almost rigidity of warped products](https://annals.math.princeton.edu/articles/13331), Annals of Mathematics 144 (1996).
* J. Cheeger and T. H. Colding, On the structure of spaces with Ricci curvature bounded below,
  [I](https://doi.org/10.4310/jdg/1214459974),
  [II](https://doi.org/10.4310/jdg/1214342145),
  [III](https://doi.org/10.4310/jdg/1214342146), Journal of Differential Geometry 46 (1997) and 54 (2000).
* X. Dai and G. Wei, [Comparison Geometry for Ricci Curvature](https://web.math.ucsb.edu/~dai/Ricci-book.pdf#page=44), discussion of excess estimates in Section 2.5.

The Lean statements above specify the precise hypotheses, dimension
restrictions and constants of this implementation. The references
describe the broader program and do not certify the Lean proofs.
