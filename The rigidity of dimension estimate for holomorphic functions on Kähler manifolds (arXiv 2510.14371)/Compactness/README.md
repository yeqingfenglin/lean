# Measured compactness, uniformization and sharp dimension bounds

This project proves the main results of [Chu, Deng, Hao and Li, arXiv
2510.14371v2](https://arxiv.org/abs/2510.14371v2) with the qualifications
in [Corrections and scope](../Corrections.md). It combines measured
compactness, the §4 comparison of growth spaces, uniformization under
maximal volume growth and the results of the paper library. See the
[numbered index](../PaperIndex.md) and [RigidityCompactness.lean](RigidityCompactness.lean).
This directory is a separate Lake project. It uses the [parent paper
library](../README.md) through the relative dependency `..`. Keep the
parent directory when checking out this project. The parent package
also builds on its own.

## What to import

```lean
import RigidityCompactness

#check CheegerColding.ricci_measured_compactness
#check CheegerColding.BlowDown.compactness_at_infinity
open KahlerRigidity.Liu.ParallelComplexStructure
#check compactness_at_infinity
#check dimension_at_infinity
#check section_four_geometry
#check collapsed_measured_limit
#check collapsed_holomorphic_limit
#check theorem_1_8_via_compactness
#check mixed_polynomial_limit
#check theorem_1_8_section_four
#check lemma_4_1_and_4_3
#check theorem_1_7_paper
#check theorem_1_8_paper
#check uniformization_of_maximal_volume_growth
#check theorem_1_9
#check paper_main_results
#check KahlerRigidity.liu_criterion_iff
#check rigidity_theorems
#check rigidity_by_rank
#check theorem_6_2_rank
#check KahlerRigidity.euclidean_real_growth_eq
#check KahlerRigidity.largest_and_second_largest
#check KahlerRigidity.sharp_thresholds
```

The [paper supplement](../Corrections.md) includes the [closed fundamental form
version](Applications/StandardCheck.lean), [order and dimension statements
including zero](Applications/SectionTwoCorrections.lean), and the
[alternating comparison maps](Applications/AlternatingCheck.lean) for Lemma 4.1.
All are imported by `RigidityCompactness`.

[Statement.lean](Statement.lean) tests the public conclusions, including
the dimension of the entire limit, simultaneous limits, volume bounds, uniformization,
the joint rigidity theorem, cardinal ranks and optimality.
[GrowthRank.lean](Applications/GrowthRank.lean) proves that the relevant
spaces are finite dimensional even on compact manifolds and at real orders.
The two integer thresholds in `rigidity_by_rank` are compared directly
with `Module.rank`. [AttainedDimensions.lean](Applications/AttainedDimensions.lean)
constructs witnesses for the two greatest attainable dimensions.
[LiuCriterion.lean](Applications/LiuCriterion.lean) states Theorems 1.5–1.9
together and gives the exact fixed-order test for the volume implication.

## Geometric input

* [MeasuredCompactness.lean](CheegerColding/MeasuredCompactness.lean) takes
  complete connected Riemannian manifolds of common dimension `m+1` with
  their intrinsic distances, Ricci curvature bounded below by
  `-m (k i)^2 g` and `0 ≤ k i ≤ K`. There is one strictly increasing
  subsequence with a proper geodesic pointed measured limit. The volume
  measures are divided by the volumes of the respective unit balls. Their
  limit has full support and unit mass on the marked open unit ball.
  For `m > 0` almost every point has a Euclidean tangent, and all proper
  tangents there have the same Euclidean dimension.
* [BlowDownCompactness.lean](CheegerColding/BlowDownCompactness.lean)
  applies this result to copies of a single manifold with nonnegative Ricci
  curvature. It transports the convergence of integrals and balls back to
  the original volume measure. The centers may move. The sample maps go
  from the limit to the manifold, and the measurable return maps implement
  convergence of compactly supported continuous tests.
* [BlowDownDiagonal.lean](CheegerColding/BlowDownDiagonal.lean) and
  [CompactnessAtInfinity.lean](CheegerColding/CompactnessAtInfinity.lean)
  retain the outer scales `Rᵢ → ∞` and the tangent scales `sᵢ → 0`.
  The first subsequence has indices `φ`. For a regular point `q` of
  the first limit, the second extraction chooses increasing indices `ψ`
  and samples the centers `pᵢ = f_{ψ(i)}(q)`. The product radii
  `rᵢ = R_{φ(ψ(i))} sᵢ` still tend to infinity. When the asymptotic
  volume ratio vanishes, the ordinary ratios
  `vol(B(pᵢ,rᵢ))/rᵢ^(m+1)` tend to zero along this diagonal.
  A full-dimensional Euclidean tangent would give the strictly positive
  Euclidean unit-ball volume instead. Thus the Euclidean dimension drops.
* [KahlerCompactness.lean](Applications/KahlerCompactness.lean) gives
  `collapsed_measured_limit` directly in the paper's definitions.
  The normalized volumes now converge to Lebesgue measure divided by its
  unit-ball mass on a single real Euclidean space of dimension `j < 2n`.
  This statement precedes any dimension or growth-order hypothesis on
  holomorphic functions. The zero-dimensional case is allowed.

## Holomorphic functions

In [KahlerFamilies.lean](Applications/KahlerFamilies.lean), one Euclidean
model works for every growth order. For each order `d` a common subsequence
gives a linearly independent family of polynomials with the full source
dimension. The functions converge locally uniformly, with a uniform estimate
also valid at nonsampled points of each bounded source ball.

[KahlerLimitSpace.lean](Applications/KahlerLimitSpace.lean) constructs
the whole span. Its `finrank_space`, `degree_le`, `approximated` and
`square_limit` show that every member has degree at most `d` and arises
as a limit. The same approximants squared lie in order `2*d` and converge
to the square. Products have the ball mean value property.

The theorem `KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_8_via_compactness`
uses the compatible real and complex atlases, a complete intrinsic metric,
a parallel complex structure, nonnegative bisectional curvature, real
dimension `m+1 = 2*n` and the binomial threshold. The threshold excludes
compactness of the source. The proof assumes failure of maximal volume
growth and applies the collapsed alternative. Pairwise mean identities
imply `J Jᵀ = 0` for the polynomial Jacobian over the rational function
field. The [rank argument](../KahlerRigidity/CheegerColding/RankBound.lean)
then gives

```text
finrank ℂ (O n p d) ≤ choose (j/2+d) d ≤ choose (n-1+d) d.
```

Here `j/2` denotes integer division. The last inequality contradicts the
threshold. The conclusion is maximal volume growth.

### The comparison of polynomial spaces

[MixedLimitBridge.lean](Applications/MixedLimitBridge.lean) treats
varying subspaces on rescalings of the same manifold. The flat frame
and the parallel complex structure give a single compression of
multiplication by $i$. For $n+1\le k<2n$ one orthogonal identification
of $\mathbb R^k$ with $\mathbb C^{k-n}\times\mathbb R^{2n-k}$ works
at every order on the given subsequence. Restriction to real coordinates
and holomorphic continuation give explicit polynomials of the same
degree with harmonic real slices.

[SectionFour.lean](Applications/SectionFour.lean) applies the same
compression to each limit and its square. The [analytic Hessian computation](../KahlerRigidity/MixedLaplacian.lean)
identifies the formal Laplacians. With a single real variable, the square
identity kills its derivative. With two or more, the [intersection with
the conjugate space](../KahlerRigidity/ConjugateSpace.lean) is independent
of all real variables. The harmonic dimension formula bounds the sum
of the two spaces. The resulting dimension is at most $N_3$.
This argument includes $k\le n$ and the zero-dimensional limit.

### The proofs in Sections 4.1 and 4.2

[SectionFourIdentification.lean](Applications/SectionFourIdentification.lean)
extracts one limit space for a sequence of subspaces of equal dimension.
Each limit has an approximating sequence in the prescribed subspaces.
It converges on every compact set in the limit coordinates and on bounded
balls on the source. Squaring that same sequence realizes the square at
order $2d$. When $n<k<2n$, one orthogonal identification gives the mixed
description of the entire space and its squares. The convergence and both
descriptions use one subsequence.

[SectionFourFunctions.lean](Applications/SectionFourFunctions.lean) and
[SectionFourPaper.lean](Applications/SectionFourPaper.lean) use these
limits in two ways.

* In §4.1, Lemma 2.9 and Remark 2.11 give a bound of order $d^{n-1}$.
  This yields Theorem 1.7 for a single large integral order.
  [Remark 4.2](../KahlerRigidity/PaperLiuThreshold.lean) specifies
  exactly which bound is exceeded.
* In §4.2, the [conjugation lemmas](../KahlerRigidity/PaperConjugation.lean)
  and [coefficient induction](../KahlerRigidity/PaperCoefficientInduction.lean)
  handle the intersections with the conjugate spaces. The [dimension
  count](../KahlerRigidity/PaperIntersection.lean) gives the sharp bound
  $N_3$ in the real case, the one-real-variable case and the mixed case with
  at least two real variables. This proves Theorem 1.8.

[SectionFourDimension.lean](Applications/SectionFourDimension.lean)
proves that the whole limit has Hausdorff dimension at most $2n-1$.
The proof finds a regular point in each nonempty open set and excludes
a full-dimensional Euclidean tangent by the dimension bound. See the
[geometric proof](../CheegerColding.md#dimension-of-the-entire-collapsed-limit)
and [CollapsedDimension.lean](CheegerColding/CollapsedDimension.lean).

## From volume growth to Theorem 1.9

[VolumeUniformization.lean](Applications/VolumeUniformization.lean)
assumes maximal volume growth. The scalar theory in [VolumeJets.lean](Applications/VolumeJets.lean)
gives a proper tuple and holomorphic functions with prescribed first jets.
[RadialFrequency.lean](Applications/RadialFrequency.lean),
[ConeVectorSolve.lean](Applications/ConeVectorSolve.lean) and
[ConeEuler.lean](Applications/ConeEuler.lean) give local Euler actions.
The [global derivation](../KahlerRigidity/UniformEuler.lean) and its
[dynamics](../KahlerRigidity/UniformDynamics.lean) give holomorphic
coordinates with a holomorphic inverse. The [proof guide](../ProofGuide.md)
details these steps.

[SecondRigidity.lean](Applications/SecondRigidity.lean) obtains the volume
hypothesis from Theorem 1.8, using the compatible atlas to determine the
real dimension. [RigidityTheorems.lean](Applications/RigidityTheorems.lean)
states both thresholds together. [SharpThresholds.lean](Applications/SharpThresholds.lean)
proves minimality of all three integer bounds with the examples in the paper.

[SectionalQuestions.lean](Applications/SectionalQuestions.lean)
proves the order-one and curve cases of Questions 6.1–6.3. The [sectional
null directions](Applications/SectionalNullity.lean) give further necessary
conditions. The [introductory conjectures](Applications/IntroductoryStatements.lean)
are formal propositions. The projective target has [affine
charts](Applications/ProjectiveCharts.lean), a [compact Hausdorff
topology](Applications/ProjectiveCompact.lean) and an explicit [identification
in dimension one](Applications/ProjectiveLine.lean).

## Verification

Run the following commands from `Compactness/` with Lean 4.33.1.
The [local manifest](lake-manifest.json) and the [parent manifest](../lake-manifest.json)
pin the external dependencies. See [Verification.txt](Verification.txt)
for the recorded results.

```sh
lake build
lake env lean -j1 Audit.lean
lake env lean -j1 Statement.lean
lake env lean -j1 DependencyCheck.lean
lake env lean -j1 Probe.lean
lake env lean -j1 --run Replay.lean
```

On PowerShell 7, `./Verify.ps1` performs these checks and compares the
audit and replay counts. It uses one Lean thread. The default Lake target
imports every local module in both libraries and all applications.

[Audit.lean](Audit.lean) checks the axioms of every local declaration,
including private ones, and follows dependencies through proof terms.
The checks include the independent compactness arguments, the simultaneous
limits, 65 references for Theorem 1.9 and independence of the volume
uniformization result from both dimension thresholds.
[DependencyCheck.lean](DependencyCheck.lean) checks transitive references to the earlier conditional reductions and traces the main proof paths. [Probe.lean](Probe.lean) displays the public definitions and hypotheses.
[Replay.lean](Replay.lean) rebuilds the
logical declarations in a kernel environment initialized only with the
external imports. It compares repeated theorem statements and proof
terms before deduplicating them. The compiler's auxiliary recursion code
is excluded from replay. The corresponding logical definition is checked,
and the audit verifies that the compiler helper is outside the proof graph.

Adapted PoincareLib code is covered by its [license](licenses/PoincareLib-LICENSE.txt)
and [notices](licenses/PoincareLib-NOTICE.txt). References in the notices
to additional third-party files refer to the [pinned upstream source](https://github.com/frenzymath/PoincareConjecture/tree/62db01af9388dc1d9b56b66d6674f4c09b2318a2).
