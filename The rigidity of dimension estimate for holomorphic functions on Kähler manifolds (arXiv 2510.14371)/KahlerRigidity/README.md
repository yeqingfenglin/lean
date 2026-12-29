# Source index for the rigidity paper

The [project overview](../README.md) gives the hypotheses, theorem numbers and build commands. Start with [DimensionRigidity.lean](CheegerColding/DimensionRigidity.lean) for Theorem 1.8, [LinearUniformization.lean](CheegerColding/LinearUniformization.lean) for the linear case of Theorem 1.9, or [CoverMetric.lean](CoverMetric.lean) for the first rigidity implication.

## What remains unfinished

The first threshold still needs covering data and a geometric complex-line splitting theorem. General uniformization is missing at the second threshold. The sharpness example uses a coordinate definition of curvature.

## Growth spaces, jets and first rigidity

* [Growth](Growth.lean) and [Manifold](Manifold.lean) define the growth spaces, holomorphic algebra and pullbacks. [ThreeCircle](ThreeCircle.lean) and [Taylor](Taylor.lean) turn annular comparison into an order bound and an injective jet map.
* [Liouville](Liouville.lean) and [Euclidean](Euclidean.lean) give the Euclidean dimension and the calculation with a compact factor. [Dichotomy](Dichotomy.lean) transfers the equality direction across a biholomorphic isometry.
* [Jets](Jets.lean), [Coefficients](Coefficients.lean), [Splitting](Splitting.lean) and [Product](Product.lean) construct an extremal on a residual factor. [LineSplitting](LineSplitting.lean) iterates a supplied complex-line splitting.
* [Unitary](Unitary.lean) identifies the unitary affine form of holomorphic isometries. [Deck](Deck.lean), [FlatCover](FlatCover.lean), [Sheets](Sheets.lean), [First](First.lean) and [Biholomorphic](Biholomorphic.lean) control the deck action and descent.

## Estimates and the second threshold

* [LiuThreeCircle](LiuThreeCircle.lean) proves the forward three-circle theorem. [ChengYau](ChengYau.lean) and [ChengYauMetric](ChengYauMetric.lean) supply gradient and metric estimates. [LiuApplications](LiuApplications.lean) combines them for the source geometry. The [estimate guide](../Estimates.md) describes the analytic estimates used here and in the sibling uniformization package.
* [HarmonicDimension](HarmonicDimension.lean) gives the dimension of the partial Laplacian kernel when at least one real coordinate is present. [RealLaplacian](RealLaplacian.lean), [Second](Second.lean) and [Conjugation](Conjugation.lean) relate polynomial identities to the limiting dimension.
* [Normalized](Normalized.lean), [Ascoli](Ascoli.lean), [LimitDegree](LimitDegree.lean), [Comparison](Comparison.lean), [ScalarLimit](ScalarLimit.lean) and [Collapsed](Collapsed.lean) give the abstract argument from comparison data. The [Euclidean limit modules](CheegerColding.lean) specialize the analysis to the application.
* The [Compactness subproject](../Compactness/README.md) constructs the Euclidean model in [Section 4](../CheegerColding.md) and proves [Theorem 1.8 via measured limits](../Compactness/Applications/KahlerFamilies.lean#L127).
* [SourceRank](CheegerColding/SourceRank.lean), [Amplification](CheegerColding/Amplification.lean), [Sampling](CheegerColding/Sampling.lean) and [SamplingVolume](CheegerColding/SamplingVolume.lean) give the direct route to [maximal volume growth](CheegerColding/MaximalVolume.lean).

## Sharpness in Section 5

[PathMetric](PathMetric.lean) and [Walk](Walk.lean) define distance by lengths of finite concatenations of $C^1$ arcs. [Complete](Complete.lean) establishes completeness and [Radial](Radial.lean) gives the radial asymptotic. [ExampleCurvature](ExampleCurvature.lean) computes the coordinate curvature and checks the squared speed for the same coefficients. [Weights](Weights.lean), [Sharpness](Sharpness.lean), [ExampleDimension](ExampleDimension.lean) and [ExampleManifold](ExampleManifold.lean) identify the permitted monomials and compute the dimension of the full growth space.
