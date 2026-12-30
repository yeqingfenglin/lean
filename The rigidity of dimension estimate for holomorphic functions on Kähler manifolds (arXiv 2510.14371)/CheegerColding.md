# Euclidean limits and the holomorphic dimension threshold

This Lean 4 development treats the part of Section 4 of [Chu, Deng, Hao and Li, arXiv:2510.14371v2](https://arxiv.org/pdf/2510.14371v2) needed for maximal volume growth. The comparison with mixed complex coordinates comes from [Gang Liu's volume growth paper](https://arxiv.org/pdf/1403.3834), especially Lemmas 2 and 4.

This note describes the abstract metric modules and their later specialization to the Kähler setting. See [the project overview](README.md) for the final theorems. The [fixed-ball proof](ProofGuide.md) derives the volume conclusion independently of the existence of any limit model.

## Constructing the model in Section 4

The [Compactness subproject](Compactness/README.md) constructs the geometric inputs from the hypotheses of Theorem 1.8. Import `RigidityCompactness` there. The [collapsed alternative](Compactness/Applications/KahlerCompactness.lean) supplies the Euclidean model. The [Section 4 proof](Compactness/Applications/SectionFourPaper.lean) works directly with spaces of functions, as in the paper. A [polynomial proof](Compactness/Applications/SectionFour.lean) and the [Jacobian proof](Compactness/Applications/KahlerFamilies.lean) give two independent ways to obtain the sharp bound from the limit. See the [interface tests](Compactness/Statement.lean) for the convergence and volume statements.

## Dimension of the entire collapsed limit

Write $m+1$ for the source real dimension and assume $m>0$. The [dimension theorem](Compactness/CheegerColding/CollapsedDimension.lean) applies to every proper limit at infinity of a complete nonnegatively Ricci curved manifold with vanishing asymptotic volume ratio. It also applies to moving limits with controlled drift. The conclusion is $\dim_H Y\le m$ for the entire metric limit $Y$.

Suppose $\dim_H Y>m$. At each stage we work with a moving limit of the form $\mathbb R^k\times Z$, starting with $k=0$. We retain the strict dimension inequality through one more blow-up and split a line in the residual factor.

1. **Radial extension.** On a bounded annulus about a pole, a bad center at scale $r$ has no point within distance $r$ on a minimizing segment from the pole that continues for at least $Lr$. Contract a larger closed ball radially by $1-Cr$, where $C$ depends on $L$ and the inner radius of the annulus. [Radial comparison](Compactness/CheegerColding/RadialBadCover.lean) bounds the missing mass by $O(r)$. Each disjoint ball of radius $r$ about a bad center misses the image and has normalized mass at least $c r^{m+1}$. This gives a cover by $O(r^{-m})$ balls. [Summation over dyadic scales](Compactness/CheegerColding/RadialBadDimension.lean) and [countable stability](Compactness/CheegerColding/RadialBad.lean) give one exceptional set of Hausdorff dimension at most $m$.
2. **Retention of dimension.** Choose a real exponent $s$ strictly between $m$ and the current dimension. The [horizontal slice](Compactness/CheegerColding/CollapsedAnnulus.lean) has dimension $k\le m$. Away from it there is a bounded annulus of dimension greater than $s$ where the residual distance from the pole is bounded below. For each desired extension length a subset of dimension greater than $s$ has a common range of scales on which the extension is possible. [Iterated ball covers](Compactness/CheegerColding/RichBlowupSelection.lean) select a center and arbitrarily small radius where a further cover cannot reduce the sum of the $s$-powers of the radii. Any limiting closed ball of radius two has positive $s$-dimensional Hausdorff measure. Otherwise a [finite low-cost cover](Compactness/CheegerColding/RichBlowupCover.lean) would [transfer to the selected balls](Compactness/CheegerColding/RichBlowup.lean).
3. **One more line.** At the $i$-th selected radius $r_i$, use $L=(i+1)^2$ at the test scale $r_i/(i+1)$. In the rescaled product the segment passes within $1/(i+1)$ of the center and continues for at least $i+1$. [Equality in the product triangle inequality](Compactness/CheegerColding/CollapsedLine.lean) gives constant projection speeds. The gap from the horizontal slice bounds the residual speed below. [Product compactness](Compactness/CheegerColding/ProductBlowup.lean) gives the residual limit and its product with the original Euclidean factor on one subsequence. Two distant poles of vanishing excess give a line in the residual limit. [Splitting](Compactness/CheegerColding/CollapsedStep.lean) increases the Euclidean rank by one.
4. **Contradiction.** [Composition of approximations](Compactness/CheegerColding/CollapsedLimits.lean) preserves the drift bound at each precision. At rank $m+1$, the dimension bound on Ricci limits forces the residual factor to be a point. Euclidean volume convergence at a fixed precision and a change of center give a positive asymptotic volume ratio on the original manifold.

In [SectionFourDimension.lean](Compactness/Applications/SectionFourDimension.lean), take $m+1=2n$. The normalized measure has full support and almost every point is regular. Any nonempty open subset contains a regular point. A full-dimensional Euclidean tangent there would give ordinary noncollapse and force the limit to have dimension $2n$. Thus the rank is at most $2n-1$. The prescribed outer radii, diagonal rescalings, convergence of measures and dense regular points all refer to the same limit.

## Dimension estimate on a given model

For a complex n-dimensional chart model, write $O_d$ for the holomorphic functions of growth at most $d$, with $d$ a natural number. Given a stable Euclidean blow-down of real dimension $k$, the bound proved here is

$$
\dim_{\mathbb C} O_d \leq \binom{\lfloor k/2\rfloor+d}{d}.
$$

For $k<2n$ this is at most $\binom{n-1+d}{d}=N_3$. The threshold $N_3+1$ therefore forces maximal volume growth under the geometric inputs below. Uniformization is used only for the biholomorphic conclusion.

Import `KahlerRigidity.CheegerColding`. The abstract declarations below belong to the namespace of the same name. The easiest way to inspect the precise hypotheses is to run the following code.

```lean
import KahlerRigidity.CheegerColding
open KahlerRigidity.CheegerColding

#check finite_O
#check collapsed_euclidean
#check holomorphic_limit_polynomials
#check BlowDown.dimension_bound
#check BlowDown.weakVolume_of_contraction
#check volume_growth_of_measure_contraction
#check volume_growth_of_cheeger_colding
#check second_rigidity_of_cheeger_colding
```

| Entry point | What Lean proves |
| --- | --- |
| [`finite_O`](KahlerRigidity/CheegerColding.lean) | Evaluation on a sufficiently fine finite net detects every element of $O_d$. This establishes finite dimensionality separately from the natural-valued finrank estimate. |
| [`collapsed_euclidean`](KahlerRigidity/CheegerColding/Rigidity.lean) | Under volume comparison, either of two geometric inputs and a full-dimensional volume lower bound, failure of maximal growth yields a moving-center blow-down with $k<2n$ and vanishing unnormalized volume ratio. |
| [`holomorphic_limit_polynomials`](KahlerRigidity/CheegerColding.lean) | A family indexed by the full source dimension converges along one subsequence to linearly independent complex polynomials on real coordinates, all of degree at most $d$. The polynomials and every pairwise product have the ball mean-value property. |
| [`BlowDown.dimension_bound`](KahlerRigidity/CheegerColding/Holomorphic.lean) | The real-dimensional binomial bound, including $k=0$. |
| [`BlowDown.weakVolume_of_contraction`](KahlerRigidity/CheegerColding/ContractionIntegral.lean) | Under radial measure contraction on source balls and positive finite ball volumes, the normalized projected measures converge to normalized Lebesgue measure on every Euclidean blow-down. |
| [`volume_growth_of_measure_contraction`](KahlerRigidity/CheegerColding/Rigidity.lean) | The source transport version of Theorem 1.8 derives volume comparison, segments and normalized weak convergence in Lean. |
| [`volume_growth_of_cheeger_colding` and `second_rigidity_of_cheeger_colding`](KahlerRigidity/CheegerColding/Rigidity.lean) | The conditional implications of Theorems 1.8 and 1.9. These statements use the actual `MDifferentiable` function algebra. |

## How the geometric argument is organized

1. [Packing](KahlerRigidity/CheegerColding/Packing.lean), [finite nets](KahlerRigidity/CheegerColding/Nets.lean) and [compactness](KahlerRigidity/CheegerColding/Infinity.lean) give a proper pointed limit at infinity. The proof extracts a common subsequence of the distance matrices of countably many net points and completes the limiting pseudometric space. [Tangent](KahlerRigidity/CheegerColding/Tangent.lean) gives a proper tangent at every point of this limit.
2. [Splitting](KahlerRigidity/CheegerColding/Splitting.lean) provides two routes to a Euclidean model. The regular-point route takes a tangent at a point with Euclidean tangents. The second route maximizes the Euclidean factor dimension, bounded by packing. A nontrivial proper residual factor contains a [segment](KahlerRigidity/CheegerColding/Segment.lean). A [further tangent](KahlerRigidity/CheegerColding/Iterated.lean) at an interior point contains a line. Splitting this line contradicts maximality. This second route needs no regular-set theorem.
3. [MovingLimit](KahlerRigidity/CheegerColding/MovingLimit.lean) permits the center to drift by a bounded number of radii for each fixed tolerance. The bound may depend on the tolerance. This order of quantifiers survives iterated tangents and allows the final diagonal to have vanishing volume ratio. There is no assertion of collapse along arbitrary moving centers.
4. [Coordinates](KahlerRigidity/CheegerColding/Coordinates.lean) constructs measurable projections back to Euclidean space. [WeakVolume](KahlerRigidity/CheegerColding/WeakVolume.lean) turns local weak convergence normalized at the unit ball into convergence of complex averages on all moving balls using inner and outer cutoffs.
5. [MovingCenter](KahlerRigidity/CheegerColding/MovingCenter.lean) proves basepoint independence of growth and a uniform continuity estimate on moving balls. [LimitFamily](KahlerRigidity/CheegerColding/LimitFamily.lean) constructs a common subsequence and proves independence using triangular node evaluations. The comparison maps from the model need no continuity.
6. [TestPairing](KahlerRigidity/CheegerColding/TestPairing.lean) and [WeakStability](KahlerRigidity/CheegerColding/WeakStability.lean) transfer the weak equation using normalized $L^1$ approximation of Laplace tests. [WeakTest](KahlerRigidity/CheegerColding/WeakTest.lean) and [WeakMean](KahlerRigidity/CheegerColding/WeakMean.lean) prove the ball mean-value identity from distributional harmonicity. Alternatively, [Measured](KahlerRigidity/CheegerColding/Measured.lean) passes a source mean-value error directly to the limit.
7. [BallMean](KahlerRigidity/CheegerColding/BallMean.lean), [MeanValue](KahlerRigidity/CheegerColding/MeanValue.lean) and [RealPolynomial](KahlerRigidity/CheegerColding/RealPolynomial.lean) prove polynomiality by radial smoothing, differentiation of a compactly supported convolution kernel and Taylor's theorem. The growth bound forces the derivative of order $d+1$ to vanish.

## Deriving normalized volume convergence

[MeasureContraction](KahlerRigidity/CheegerColding/MeasureContraction.lean) uses the ball case of the measure contraction property in real dimension $2n$. For each ball, pole and time $0<s<1$, a transport plan starts with the volume restricted to the ball. Its pairs lie at fraction $s$ along minimizing segments to the pole. Its second marginal, multiplied by $(1-s)^{2n}$, is dominated by the ambient volume. Taking the center as the pole gives Bishop–Gromov. Taking $s=1/2$ on arbitrarily small balls gives approximate midpoints. [Midpoint](KahlerRigidity/CheegerColding/Midpoint.lean) constructs minimizing segments using properness.

Fix a translation vector $t$ and contract towards a point sampling $t/s$. On bounded sets the intermediate points project close to $(1-s)y+t$ in Euclidean coordinates. First send the blow-down index to infinity for fixed $s$, then send $s$ to zero. [ContractionPoint](KahlerRigidity/CheegerColding/ContractionPoint.lean) proves the metric estimates. [ContractionIntegral](KahlerRigidity/CheegerColding/ContractionIntegral.lean) uses the marginal inequality in both directions to obtain asymptotic translation invariance for positive continuous tests supported strictly inside a fixed ball.

[TranslationIntegral](KahlerRigidity/CheegerColding/TranslationIntegral.lean) applies this invariance to $G(z)F(z-t)$ and integrates over $t$. Fubini gives proportionality of the projected test integrals to Lebesgue integrals up to an error tending to zero. [NormalizeVolume](KahlerRigidity/CheegerColding/NormalizeVolume.lean) determines the constant by squeezing the unit ball between cutoffs. Normalizing by the source unit ball removes the absolute volume scale, so this calculation alone gives no absolute lower bound. The [diagonal argument](Compactness/CheegerColding/CompactnessAtInfinity.lean#L49) uses ordinary Euclidean volume convergence for this step.

## Why real coordinates suffice

The product of two functions in $O_d$ belongs to $O_{2d}$. The common subsequence and unit-ball normalization allow the same scalar stability theorem at order $2d$ to apply to every member and every pairwise product. A common radial averaging kernel applied to the centered product gives

$$
\sum_{j=1}^{k}\partial_j P_a\,\partial_j P_b=0
$$

as a polynomial identity. The pairing is complex bilinear. [Difference](KahlerRigidity/CheegerColding/Difference.lean), [Moments](KahlerRigidity/CheegerColding/Moments.lean) and [EuclideanBound](KahlerRigidity/CheegerColding/EuclideanBound.lean) verify the passage to first differences at zero scale and the covariance computation.

Consequently the Jacobian satisfies $JJ^{\mathsf T}=0$ over the rational function field. Its rank $r$ satisfies $2r\leq k$. Choose $r$ independent columns and clear a common denominator in the column relations. Restrict to a parallel coordinate plane through a point where that denominator is nonzero. If a linear combination vanishes there, differentiating the relations forces all its derivatives to vanish on the plane. This makes restriction injective and yields the monomial count. See [Restriction](KahlerRigidity/CheegerColding/Restriction.lean) and [RankBound](KahlerRigidity/CheegerColding/RankBound.lean).

[ComplexDirections](KahlerRigidity/CheegerColding/ComplexDirections.lean) separately proves the finite-dimensional Kähler calculation. A real $k$-plane in a complex Hermitian $n$-space has a complex part of dimension at least $k-n$. For $n<k<2n$ an adapted isometry exhibits $k-n$ complex and $2n-k$ real coordinates. Constructing the limiting complex structure from almost parallel fields is outside this result. The dimension proof above bypasses that construction.

## Specialization to a Kähler source

The imported root `KahlerRigidity` provides the following results in addition to the abstract declarations above.

* [LiuApplications.lean](KahlerRigidity/LiuApplications.lean) derives the three-circle and uniform gradient estimates from the source geometry. The proofs in [LiuRicci.lean](KahlerRigidity/LiuRicci.lean) give the curvature implications for a parallel orthogonal complex structure.
* [RicciTransport.lean](KahlerRigidity/CheegerColding/RicciTransport.lean) supplies measure contraction for Riemannian volume. The proof uses a polar change of variables, a negligible exceptional set and a radial Jacobian inequality. This gives the normalized weak convergence on a given Euclidean model.
* [StableLimit.lean](KahlerRigidity/CheegerColding/StableLimit.lean) supplies mean stability for the holomorphic sequences. [QuadraticLimit.lean](KahlerRigidity/CheegerColding/QuadraticLimit.lean) transfers quadratic contact tests from the Euclidean model using pairs of distant poles and source distance barriers. The linear terms from the opposite poles cancel. Approximation of boundary values by harmonic polynomials, comparison with both signs and integration by parts give the distributional equation. This avoids assuming either of the two test packages used in the abstract transport theorem.
* [HolomorphicVolume.lean](KahlerRigidity/CheegerColding/HolomorphicVolume.lean) proves noncollapse of any full-dimensional Euclidean blow-down under the original dimension threshold. A full-rank limiting polynomial map separates a point from the boundary of a small ball. On the source, a small regular perturbation and a critical-value argument give a fixed ball in the image. A scale-independent Lipschitz bound then gives a positive lower volume ratio. This implication takes one Euclidean model as input. The compactness proof constructs such a model under failure of maximal volume growth.
* [DimensionRigidity.lean](KahlerRigidity/CheegerColding/DimensionRigidity.lean) proves the required absolute volume lower bound at every center and scale directly from the threshold. This also gives the earlier `EuclideanVolumeLower` input in the setting of the paper.

## From the limit space to the two rigidity conclusions

[VaryingLimits.lean](KahlerRigidity/VaryingLimits.lean) handles varying subspaces with a common dimension lower bound. In [Lemmas 4.1 and 4.3](Compactness/Applications/SectionFourIdentification.lean), one extraction retains the whole limit subspace, the squares of its members at order $2d$ and the common coordinates in the mixed case. The proof of [Theorem 1.7](Compactness/Applications/SectionFourPaper.lean) uses the original harmonic dimension estimates. For Theorem 1.8 the [coefficient induction](KahlerRigidity/PaperCoefficientInduction.lean) and [intersection bounds](KahlerRigidity/PaperIntersection.lean) give the sharper conclusion. See the [proof guide](ProofGuide.md#theorem-18-via-measured-compactness).

[Measured compactness](Compactness/CheegerColding/MeasuredCompactness.lean) permits different source manifolds. The holomorphic limit argument uses rescalings of a single manifold, exactly the sequence in §4. The [bound on the entire limit](Compactness/CheegerColding/CollapsedDimension.lean) enters the comparison of function spaces through [the regular-point argument](Compactness/Applications/SectionFourDimension.lean). Finally [uniformization](Compactness/Applications/VolumeUniformization.lean) applied to the volume conclusion proves [Theorem 1.9](Compactness/Applications/SecondRigidity.lean).

The [parent audit](Audit.lean) and [parent verification record](Verification.txt) cover the metric and function-space tools. For the full measured proof and its use in Theorem 1.9, see the [combined audit](Compactness/Audit.lean), [interface tests](Compactness/Statement.lean) and [combined verification record](Compactness/Verification.txt).
