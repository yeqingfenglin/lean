# Source index for the rigidity paper

The [project overview](../README.md) gives the hypotheses and build commands. The [numbered index](../PaperIndex.md) matches the manuscript to Lean. The library in this directory can be imported as `KahlerRigidity`. For the complete set of theorems, use `import RigidityCompactness` in the [combined Lake project](../Compactness/).

## Starting points

[MaximalRigidity](MaximalRigidity.lean) proves Theorem 1.5. [PaperDeckRigidity](PaperDeckRigidity.lean) proves Theorem 1.6 by splitting and translation. [FirstRigidity](FirstRigidity.lean) is the independent curvature proof. [SectionFourPaper](../Compactness/Applications/SectionFourPaper.lean) proves Theorems 1.7 and 1.8 using measured limits. [DimensionRigidity](CheegerColding/DimensionRigidity.lean) proves Theorem 1.8 by sampling. [SecondRigidity](../Compactness/Applications/SecondRigidity.lean) proves Theorem 1.9 for arbitrary positive integral order. See [RigidityTheorems](../Compactness/Applications/RigidityTheorems.lean) for a common statement at a fixed order, [LiuCriterion](../Compactness/Applications/LiuCriterion.lean) for Theorems 1.5–1.9 including real orders and [SharpThresholds](../Compactness/Applications/SharpThresholds.lean) for minimality.

[GrowthRank](../Compactness/Applications/GrowthRank.lean) proves finite dimensionality and gives the bounds with cardinal ranks. [AttainedDimensions](../Compactness/Applications/AttainedDimensions.lean) proves that the two greatest values are attained in the same geometric class.

## Growth spaces, jets and first rigidity

* [Growth](Growth.lean) and [Manifold](Manifold.lean) define the growth spaces, holomorphic algebra and pullbacks. [ThreeCircle](ThreeCircle.lean) and [Taylor](Taylor.lean) turn annular comparison into an order bound and an injective jet map.
* [Liouville](Liouville.lean) and [Euclidean](Euclidean.lean) give the Euclidean dimension and the calculation with a compact factor. [Dichotomy](Dichotomy.lean) transfers the equality direction across a biholomorphic isometry.
* [Jets](Jets.lean), [Coefficients](Coefficients.lean), [Splitting](Splitting.lean) and [Product](Product.lean) construct an extremal on a residual factor. [LineSplitting](LineSplitting.lean) iterates a supplied complex-line splitting.
* [PaperCovariant](PaperCovariant.lean) identifies the vanishing orders from iterated covariant differentiation and from Taylor coefficients. [PaperStatementsGrowth](PaperStatementsGrowth.lean) and [PaperStatementsReal](PaperStatementsReal.lean) treat real growth exponents.
* [ExtremalSplit](ExtremalSplit.lean) provides Theorem 2.5 for nonconstant extremals of any positive degree. The proof uses the [matrix estimate](ExtremalSplitMatrix.lean), [frequency](ExtremalSplitFrequency.lean), [rigidity of equality](ExtremalSplitRigidity.lean), [parallel field](ExtremalSplitField.lean) and [linear-growth function](ExtremalSplitLinear.lean).
* [PaperSplitting](PaperSplitting.lean) supplies the split at each stage of Theorem 3.1 and Corollary 3.2.
* [Unitary](Unitary.lean) identifies the unitary affine form of holomorphic isometries. [Deck](Deck.lean), [FlatCover](FlatCover.lean), [Sheets](Sheets.lean), [First](First.lean) and [Biholomorphic](Biholomorphic.lean) control the deck action and descent. [PaperAuxiliaryTranslation](PaperAuxiliaryTranslation.lean) and [PaperDeckRigidityCover](PaperDeckRigidityCover.lean) give the translation proof in §3.

## Estimates and the second threshold

* [LiuThreeCircle](LiuThreeCircle.lean) proves the forward three-circle theorem. [ChengYau](ChengYau.lean) and [ChengYauMetric](ChengYauMetric.lean) supply gradient and metric estimates. [LiuApplications](LiuApplications.lean) combines them for the source geometry. The [estimate guide](../Estimates.md) describes the analytic estimates used here and in uniformization.
* [HarmonicDimension](HarmonicDimension.lean) gives the dimension of the partial Laplacian kernel when at least one real coordinate is present. [RealLaplacian](RealLaplacian.lean), [Second](Second.lean) and [Conjugation](Conjugation.lean) relate polynomial identities to the limiting dimension.
* [Normalized](Normalized.lean), [Ascoli](Ascoli.lean), [LimitDegree](LimitDegree.lean), [Comparison](Comparison.lean), [ScalarLimit](ScalarLimit.lean) and [Collapsed](Collapsed.lean) give the abstract argument from comparison data. The [Euclidean limit modules](CheegerColding.lean) specialize the analysis to the application.
* The [Compactness subproject](../Compactness/README.md) constructs the Euclidean model for [Section 4](../CheegerColding.md) and [the common limit space](../Compactness/Applications/SectionFourIdentification.lean).
* [PaperAuxiliaryDimension](PaperAuxiliaryDimension.lean), [PaperAuxiliaryBounds](PaperAuxiliaryBounds.lean) and [PaperLiuThreshold](PaperLiuThreshold.lean) give the estimates for §4.1. [PaperCoefficientInduction](PaperCoefficientInduction.lean), [PaperConjugation](PaperConjugation.lean) and [PaperIntersection](PaperIntersection.lean) prove Lemmas 4.4 and 4.5 and the three dimension bounds in §4.2.
* [SourceRank](CheegerColding/SourceRank.lean), [Amplification](CheegerColding/Amplification.lean), [Sampling](CheegerColding/Sampling.lean) and [SamplingVolume](CheegerColding/SamplingVolume.lean) give the direct route to [maximal volume growth](CheegerColding/MaximalVolume.lean).

## Uniformization under maximal volume growth

* [VolumeUniformization](../Compactness/Applications/VolumeUniformization.lean) starts with a positive volume ratio. [VolumeJets](../Compactness/Applications/VolumeJets.lean) constructs a proper holomorphic tuple using [domain estimates](DomainSolution.lean), [scale separation](../Compactness/Applications/ConeProper.lean), [growth projections](GrowthRealProjection.lean) and [growth gaps](GrowthRealGap.lean).
* [ProperWeight](ProperWeight.lean) and [ProperWeightStrict](ProperWeightStrict.lean) turn proper coordinates into a smooth strictly plurisubharmonic weight. [JetControl](JetControl.lean) gives point separation and the local coordinates.
* [VectorBochner](VectorBochner.lean), [VectorSolution](VectorSolution.lean), [VectorEnergy](VectorEnergy.lean), [VectorClosed](VectorClosed.lean), [VectorHolomorphic](VectorHolomorphic.lean) and [VectorEstimate](VectorEstimate.lean) give the weighted estimate for tangent fields.
* [RadialFrequency](../Compactness/Applications/RadialFrequency.lean) and [ConeEuler](../Compactness/Applications/ConeEuler.lean) give local Euler actions. [UniformEuler](UniformEuler.lean) constructs the global derivation. [UniformDerivation](UniformDerivation.lean) and [UniformDynamics](UniformDynamics.lean) produce the global biholomorphism.
* [ChartDimension](ChartDimension.lean) and [AtlasDimension](AtlasDimension.lean) give the real dimension from the compatible complex atlas.

## Other routes and analytic estimates

* [LinearFactor](LinearFactor.lean) builds the complete Kähler factor and holomorphic product equivalence from a linear-growth function. [UniformCover](UniformCover.lean) proves finiteness of the fundamental group and descent from a uniformized cover.
* [CurveUniformization](CurveUniformization.lean) proves Theorem 1.9 on curves at all orders using the finite valence, harmonic construction and root extraction modules. [LinearUniformization](CheegerColding/LinearUniformization.lean) covers linear growth in any dimension.
* [HighGrowthFibers](HighGrowthFibers.lean) gives the covering and fiber bounds. [Division](Division.lean) proves the growth estimate for a holomorphic quotient.
* [HighGrowthStrictWeight](HighGrowthStrictWeight.lean) combines the [Jacobian identity](JacobianRank.lean), [envelope](Envelope.lean), [inverse chart regularity](RealInverse.lean), [local convolution](LocalPSH.lean) and [global smoothing](RichbergGlobal.lean).
* [HighGrowthInterpolation](HighGrowthInterpolation.lean) prescribes first jets at finite sets using [weighted approximation](JetApproximation.lean), [simultaneous logarithmic poles](JetPoles.lean) and [local convergence](JetConvergence.lean).

## Sharpness in Section 5

[PathMetric](PathMetric.lean) and [Walk](Walk.lean) define distance by lengths of finite concatenations of $C^1$ arcs. [Complete](Complete.lean) establishes completeness and [Radial](Radial.lean) gives the radial asymptotic. [ExampleCurvature](ExampleCurvature.lean) computes the coordinate curvature and checks the squared speed for the same coefficients. [Weights](Weights.lean), [Sharpness](Sharpness.lean), [ExampleDimension](ExampleDimension.lean) and [ExampleManifold](ExampleManifold.lean) identify the permitted monomials and compute the dimension of the full growth space.

[ExampleConnection](ExampleConnection.lean), [distance](ExampleConnectionDistance.lean) and [atlas compatibility](ExampleConnectionAtlas.lean) realize the coordinate calculation in the abstract geometry. [ExampleConnectionSharpness](ExampleConnectionSharpness.lean) states Proposition 5.1 and existence in each positive dimension and order. [ExampleFamily](ExampleFamily.lean) and [ExampleFamilySeparation](ExampleFamilySeparation.lean) give infinitely many examples and distinguish their parameters up to biholomorphic isometry.

## Rigidity and sharp thresholds

* [CoverLift](CoverLift.lean) builds the complete Kähler universal cover and proves the order estimate on compact factors. [PaperAuxiliaryCover](PaperAuxiliaryCover.lean) proves Lemma 2.6.
* [Thresholds](Thresholds.lean) proves Theorem 1.7 and prescribes leading terms at equality. [DirectionalJets](DirectionalJets.lean) proves convergence of the leading term on scaled directions and restriction to proper subspaces.
* [ExtremalRays](ExtremalRays.lean), [NullTangent](NullTangent.lean) and [NullSpan](NullSpan.lean) use strict radial comparison to find null directions. [LeadingBound](LeadingBound.lean), [Peaking](Peaking.lean), [HolomorphicPolarization](HolomorphicPolarization.lean) and [MaximalCurvature](MaximalCurvature.lean) force flat curvature at equality.
* [FlatCurve](FlatCurve.lean) proves the isometric differential formula for the flat exponential in all dimensions. [FlatHolomorphic](FlatHolomorphic.lean), [RadialDescent](RadialDescent.lean), [FlatDescent](FlatDescent.lean), [LinearIsometry](LinearIsometry.lean) and [MaximalRigidity](MaximalRigidity.lean) prove both directions of Theorem 1.5. [CurveRigidity](CurveRigidity.lean) treats the first threshold for curves.
* [ComplexLine](ComplexLine.lean), [ExtremalFactor](ExtremalFactor.lean) and [HolomorphicFlowProduct](HolomorphicFlowProduct.lean) give the metric and holomorphic splitting results for linear growth.
* [VaryingLimits](VaryingLimits.lean) handles varying subspaces. [HighGrowth](HighGrowth.lean) and [HighGrowthField](HighGrowthField.lean) give the algebraic consequences of the second threshold.
* [CompactFactor](CompactFactor.lean), [the projective line](CompactFactorProjectiveLine.lean) and [the global connection](CompactFactorConnection.lean) treat the example in §1.2. [Intrinsic distances](CompactFactorDistance.lean) and [Riemannian volumes](CompactFactorVolume.lean) yield the combined [sharpness result](CompactFactorSharpness.lean). [ProjectiveLine](../Compactness/Applications/ProjectiveLine.lean) identifies the sphere model with the projective line.
* [SectionalRigidity](SectionalRigidity.lean) proves Theorem 6.2 under the weaker curvature sign. [SectionalQuestions](../Compactness/Applications/SectionalQuestions.lean) treats order one and dimension one in Questions 6.1–6.3. [SectionalNullity](../Compactness/Applications/SectionalNullity.lean) relates the growth dimension to the span of the directions of zero holomorphic sectional curvature.
