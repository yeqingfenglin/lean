# Correspondence with the paper

This checklist uses the eleven numbered results in [Deng, Hu, Huang, Liu, Sheng and Zhang, arXiv:2611.41865v1](https://arxiv.org/abs/2611.41865v1). The entries below are theorems in the namespace `PDEWeak`. They can all be inspected after `import InteriorRough`. The [axiom and dependency check](Audit.lean) and [kernel replay](Replay.lean) have separate purposes. They check the formal proofs. The correspondence with the mathematical text is a reading of the definitions and arguments.

| Result | Lean entry | Assumptions and conclusion checked |
| --- | --- | --- |
| Theorem 1.1 | [`interior_c2beta_full_norm`](PDEWeak/LLZFullNorm.lean) | $n\ge2$, $1-2/n<\alpha\le1$, $0<\beta<1$. Positive lower bound and full Hölder norm of $f$ on $B_2$. The full real $C^{2,\beta}$ norm is bounded on $B_1$. |
| Theorem 1.2 | [`interior_c11_theorem_1_2`](PDEWeak/RoughTheorem.lean) | The same range for $n,\alpha$. Only $L^1$ for $f$, an a.e. positive floor and distributional Laplacian lower bound for its root, and an upper bound on the root mean. Full $C^{1,1}$ estimate on $B_1$. |
| Corollary 1.1 | [`interior_smooth`](PDEWeak/InteriorSmooth.lean) | Smooth strictly positive density on an open set. No uniform positive floor or boundary hypothesis. |
| Lemma 2.1 | [`RoughContact.rough_green_lemma`](PDEWeak/RoughGreen.lean) | Regularity, plurisubharmonicity, error, two matrix inequalities, determinant bounds, spherical trace identity. The pointwise estimate uses the precise representative. The original density satisfies the corresponding inequality a.e. |
| Proposition 3.1 | [`proposition_3_1`](PDEWeak/HolderPropositions.lean) | Actual supremum on the open ball, open-ball inclusion, $\gamma=\beta\delta/[\tau(2-n\delta)]$. |
| Proposition 3.2 | [`proposition_3_2`](PDEWeak/HolderPropositions.lean) | $0\le Q_t u\le C t^{2-\tau\mu}$ through $t=1/2$. The result includes $\mu=0$. |
| Proposition 4.1 | [`RoughContact.proposition_4_1`](PDEWeak/RoughContactPropositions.lean) | The unit-ball contact estimate with the root mean. [`unitBallConstantDependence`](PDEWeak/RoughContactSup.lean) also gives the explicit dependence on the precise representative. |
| Proposition 4.2 | [`RoughContact.proposition_4_2`](PDEWeak/RoughContactPropositions.lean) | The closed ball lies inside $B_1$. The supremum is on the open ball. The cost has exponent $2(n-1)^2\delta/(2-n\delta)$. |
| Proposition 4.3 | [`RoughContact.proposition_4_3`](PDEWeak/RoughContactLaplacian.lean) | Quadratic averaging error and bounded distributional Laplacian density with the factor $8(n+1)$. |
| Proposition 4.4 | [`BTSolution.rough_interior_W2p`](PDEWeak/RoughPoissonLocal.lean) | Weak second derivatives in $L^p$ on every smaller concentric ball, for $1\le p<\infty$, before linearization. |
| Lemma A.1 | [`lemma_A_1_sup`](PDEWeak/Appendix.lean) | Continuity, compact containment and the two Green error inequalities give the full $C^{1,a}$ bound with the actual supremum on $B_R$. No initial derivative bound is assumed. |

[Theorem11.lean](Theorem11.lean) and [Theorem12.lean](Theorem12.lean) expand the equations and norms using the canonical Bedford–Taylor measure. In the convention of the pinned library the density of the top measure is $(n!/\pi^n)f$. A positive lower bound and upper bounds for input norms are parameters. In particular the output constants are chosen before the solution and its density.

## Which arguments are used

### Section 2

The [flux identity](InteriorCMA/SphereFlux.lean), [spherical derivative](InteriorCMA/SphereDerivative.lean) and [trace identity](InteriorCMA/TraceIdentity.lean) give the relation between the sphere and Green averages. For the $C^2$ assertion, [translation estimates](InteriorCMA/GreenLip.lean) and [smooth approximation](InteriorCMA/GreenRegularity.lean) give a continuous derivative at each averaging step. The real coordinate boundary formula for the second derivative of the ball average in the paper is not needed as a separate identity. Positivity and the trace bound control the largest eigenvalue. The [distributional mixed inequality](PDEWeak/RoughMixedDistribution.lean) establishes the constant-matrix case of the cited comparison theorem. The proof uses it with the determinant-one trace characterization.

### Section 3

The [two-scale contact](InteriorCMA/TwoScale.lean) and [choice of radii](InteriorCMA/Radius.lean) give the localized estimate. Applying it on the closed half ball gives the open-ball formulation with a fixed factor $2^\gamma$ in the constant. The [weighted maximum](InteriorCMA/Weighted.lean) uses a closed-ball maximum, so no attainment of the supremum on an open ball is required.

Set $\tau=1-\beta/2$. [Subtracting an affine Taylor polynomial](PDEWeak/SharpGain.lean) leaves the Green error unchanged. Applying the analytic estimate of Appendix A gives the exponent $1-\tau(1-\alpha)$. The [iteration](PDEWeak/SharpIteration.lean) gives

$$
\alpha_j=1-\tau^j(1-\alpha).
$$

The loss vanishes already at the start for $\alpha=1$. The proof uses [uniform translated and rescaled balls](PDEWeak/InteriorGain.lean) in place of the final automorphism argument. [`holder_from_BT`](PDEWeak/Estimates.lean) keeps the original density exponent, crosses the strict Li–Li–Zhang threshold, and chooses an exponent below one for that citation. The older interpolation in `InteriorCMA/Iteration.lean` remains a separate estimate. The dependency audit excludes it from this step.

The [proof of the cited Li–Li–Zhang estimate](ProofGuide.md) uses the first-order improvement independently of any second-order conclusion. Its auxiliary need for an arbitrarily high gradient exponent is handled by lowering the density exponent. The comparison problem has constant boundary data. The proof checks the endpoint exponent by iteration for the linearized equation.

### Section 4 and the corollary

The [Section 4 guide](RoughGuide.md) follows the contact inequality, scaling, weighted maximum, distributional Laplacian, local Sobolev estimate, cofactor equation, weak Harnack bound, annular cancellation, Newton potential and harmonic remainder. Adding a quadratic absorbs the source in the weak inequality before applying homogeneous Harnack. The [uncorrected source inequality](PDEWeak/RoughWeakUncorrected.lean) is also proved. The dependency checks exclude the Hölder-density conclusion from this argument.

The [smoothness corollary](PDEWeak/InteriorSmooth.lean) follows the first proof through the local $C^{2,1/2}$ estimate. It then uses the smooth elliptic bootstrap from the pinned KE-ball library. This avoids the detour through $W^{2,p}$ and the cited Błocki–Dinew criterion. The second proof of the same corollary at the end of Section 4 is not formalized separately.

### Appendix A

The paper estimates the mass of the Riesz measure, splits the Newton potential into near and far parts and estimates a harmonic remainder. The [Lean proof](PDEWeak/GreenGradient.lean) makes the same small-scale and large-scale split for **differences of double Green averages**. It needs only the absolute error estimate. It works on finite-dimensional real inner product spaces, including real dimension two.

Write $F_t=G_tG_t$. On an interior ball $|u-F_tu|\le2Kt^{1+a}$. By [commutation](InteriorCMA/GreenCommute.lean),

$$
F_tu-F_{t/2}u=F_t(u-F_{t/2}u)-F_{t/2}(u-F_tu).
$$

The [local operator bounds](InteriorCMA/GreenTwice.lean) give costs of order $t^{-1}$ and $t^{-2}$ for the first and second derivatives. Thus the two dyadic increments have bounds $CKt^a$ and $CKt^{a-1}$. For two points at distance $d$, the [summation](PDEWeak/DyadicGradient.lean) bounds the gradient tail at scales below $d$ by a geometric series. Above $d$ it applies the mean value theorem and sums $CKd\,t^{a-1}$. The initial scale is controlled by the supremum of $u$. Uniform convergence of derivatives identifies the limit with the actual Fréchet derivative. [Localization](PDEWeak/Appendix.lean) restricts all averaging radii to a smaller ball before extending the function.

This method does not require a separate formalization of the Riesz measure construction in Appendix A. The statements counted above are the paper's numbered results. Background examples, general results from the bibliography, and multiple proofs of one assertion are outside that count.
