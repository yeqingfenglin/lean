# Measured compactness for Kähler dimension rigidity

This project checks the compactness step in Section 4 of *The rigidity of
dimension estimate for holomorphic functions on Kähler manifolds*
([arXiv 2510.14371v2](https://arxiv.org/abs/2510.14371v2)) and its application
to Theorem 1.8. The entry point is [RigidityCompactness.lean](RigidityCompactness.lean).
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
#check collapsed_measured_limit
#check collapsed_holomorphic_limit
#check theorem_1_8_via_compactness
```

[Statement.lean](Statement.lean) contains two checked uses of the interface.
The first spells out the moving-ball limit. The second writes the conclusion
of Theorem 1.8 directly as a positive lower bound on ball volumes.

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

### Scope

The argument directly proves the dimension drop for the Euclidean
tangents it uses. It makes no assertion about the Hausdorff dimension of
the whole collapsed limit. The real-coordinate count replaces the paper's
three cases in mixed coordinates. The function argument concerns the
whole fixed growth space as used for Theorem 1.8. Arbitrarily varying
subspaces in the full statement of Liu's lemma, a general mixed complex
coordinate theorem, and uniformization for Theorem 1.9 are outside this
package.

## Verification

Run the following commands from `Compactness/` with Lean 4.33.1.
The [local manifest](lake-manifest.json) and the [parent manifest](../lake-manifest.json)
pin the external dependencies. See [Verification.txt](Verification.txt)
for the recorded results.

```sh
lake build
lake env lean -j1 Audit.lean
lake env lean -j1 Statement.lean
lake env lean -j1 --run Replay.lean
```

On PowerShell 7, `./Verify.ps1` performs these checks and compares the
audit and replay counts. It uses one Lean thread. The default Lake
target contains all six application modules, the selected geometric
library and the paper modules they import.

[Audit.lean](Audit.lean) checks every local declaration, including private
ones, and checks the dependency graph of the final proof. It requires
explicit references to 23 steps in the compactness route and rejects
the alternate fixed-ball proof. [Replay.lean](Replay.lean) rebuilds the
logical declarations in a kernel environment initialized only with the
external imports. It compares repeated theorem statements and proof
terms before deduplicating them. The compiler's auxiliary recursion code
is excluded from replay. The corresponding logical definition is checked,
and the audit verifies that the compiler helper is outside the proof graph.

Adapted PoincareLib code is covered by its [license](licenses/PoincareLib-LICENSE.txt)
and [notices](licenses/PoincareLib-NOTICE.txt). References in the notices
to additional third-party files refer to the [pinned upstream source](https://github.com/frenzymath/PoincareConjecture/tree/62db01af9388dc1d9b56b66d6674f4c09b2318a2).
