# An optimal interior $C^{2,\beta}$ estimate for the complex Monge–Ampère equation

This is a partial formalization of [Deng, Hu, Huang, Liu, Sheng and Zhang, arXiv:2611.41865v1](https://arxiv.org/abs/2611.41865v1). Numbering follows [the paper](https://arxiv.org/html/2611.41865v1). The main results below are **conditional on explicit analytic inputs**. Theorems 1.1 and 1.2 and Corollary 1.1 remain open in this development.

Start with [PshSubmean.lean](InteriorCMA/PshSubmean.lean) for the distributional Laplacian, [Interior.lean](InteriorCMA/Interior.lean) for the gradient iteration and [Annuli.lean](InteriorCMA/Annuli.lean) for the Newtonian kernel.

## What Lean proves

* `Green.lean` defines (2.1) by the Lebesgue average of `u(x+s y)` on the closed unit ball and the weighted interval integral in `s`. It proves continuity for a continuous ambient potential, the first-order Taylor error bound, a Hölder lower estimate, and the passage from the first inequality in (2.7) to the second with the factor 1/2. `Sphere.lean` proves the spherical Taylor bound using antipodal pairs and the polar measure.
* `Determinant.lean` derives the lower bound in (2.6) from determinant-one mixed trace tests, including the singular case by adding εI. It derives the power (n−1)δ of the lower eigenvalue from a trace upper bound and determinant floor. `Matrix.lean` proves determinant monotonicity and the contact trace comparison for complex positive-definite matrices. It uses a square-root congruence and a product bound for generalized eigenvalues.
* `Viscosity.lean` proves the lower-test inequality from strict comparison on balls. It uses the actual complex Hessian from PshLines, a translated quadratic perturbation, and openness of positivity among Hermitian matrices. `Contact.lean` and `TwoScale.lean` prove existence of the interior contact point, (4.4), the barrier slack, the determinant budget and the estimate at admissible scales.
* `Radius.lean`, `Weighted.lean` and `Estimates.lean` handle the remaining radius cases and the boundary-distance maximum argument in Propositions 3.1–3.2 and 4.1–4.3. The local comparison quantifies over upper bounds on the closed ball. The quadratic branch chooses the second radius directly on that ball, giving the power 2δ/(2−nδ) in place of the larger power of (4.11). It uses the matrix comparison from Section 3, bypassing (4.6)–(4.10).
* `Analysis.lean` and `Results.lean` assemble these steps for the concrete integrals in complex Euclidean space. `InteriorCMA.holder_green_error` gives the exact power 2−(1−β/2)(1−α) of (3.2). `InteriorCMA.quadratic_green_error` gives the quadratic estimate of (4.13) on the closed half ball. Both choose a uniform constant before quantifying over potentials and densities. `Dilation.lean` proves the error scaling in (4.12) and the corresponding gradient seminorm upper bound.
* `Differences.lean`, `Interpolation.lean`, `Results.lean` and `Iteration.lean` give an alternative to the use of Appendix A for differentiable potentials. From a real Hessian bound for the approximants and the improved error, they control mixed second differences and sum dyadic slopes to bound the actual Fréchet derivative. The exponent gain per step is smaller than in Lemma A.1. Writing δ = 1−α, the loss after j steps is δ/(1+jβδ/4). `InteriorCMA.reach_high_exponent` gives a uniform j, a seminorm bound and an exponent above 1−β/[n(2+β)−1] for the rescaled solution at radius 16⁻ʲ.
* `Translation.lean` removes the quantitative real Hessian estimate as a hypothesis. The displacement of two unit balls controls the integral on their difference. Applied to increments with their affine part removed, this bounds mixed differences of the actual Green means. Taking two directional limits proves `green_real_smoothing` from qualitative C² regularity and the original gradient bound. The resulting `InteriorCMA.holder_iteration` reaches the Li–Li–Zhang threshold for the original potential on a uniform positive-radius ball.
* [Interior.lean](InteriorCMA/Interior.lean) rescales and combines the estimates on overlapping balls. `holder_unit_ball` improves the gradient exponent past the Li–Li–Zhang threshold on all of $B_1$. The exponent and bound are independent of the solution. `quadratic_unit_ball` gives the full unit-ball estimate for $0<t\le 1/2$.
* [DensityMean.lean](InteriorCMA/DensityMean.lean) obtains the upper bound of the density root and the radial integrability from the corrected mean inequality and a bound on its integral. The lower bound on the root need only hold almost everywhere.
* [Taylor.lean](InteriorCMA/Taylor.lean) evaluates the second moment of a quadratic form on the unit ball and proves the pointwise second-order expansion. [Symmetry.lean](InteriorCMA/Symmetry.lean) proves integral symmetry with one compactly supported factor. [TestFunctions.lean](InteriorCMA/TestFunctions.lean) provides a common compact support and domination for the normalized differences. This yields convergence against arbitrary compactly supported $C^2$ tests in the ball.
* [PshSubmean.lean](InteriorCMA/PshSubmean.lean) derives ordinary ball submeans for the original plurisubharmonic function from the PshLines library. Under the remaining assumptions, `psh_interior_laplacian` proves the following estimates with a common constant.

$
0 \le \mathcal G_tu-u \le Ct^2,\qquad
0 \le \int u\,\Delta\psi \le 8(n+1)C \int \psi
$

Here $\mathcal G_t$ denotes the Green average, $0<t\le 1/2$, and $\psi$ is a nonnegative $C^2$ function supported in $B_1$.

* [Cofactor.lean](InteriorCMA/Cofactor.lean) tests the mixed trace inequality with the density root times the inverse complex Hessian. This proves the pointwise cofactor inequality at classical points satisfying the determinant identity. Establishing the corresponding weak divergence-form inequality for rough solutions is a separate problem.
* [Annuli.lean](InteriorCMA/Annuli.lean) proves the weak-Harnack-to-annulus estimate, summability of the absolute dyadic terms and cancellation on annuli. It identifies the directional Hessian of the power potential away from zero and gives uniform bounds for truncated integrals. The principal value at a continuity point equals the sum of the absolutely summable sequence of annular integrals. This uses the weak Harnack estimate as an input. The dimensional normalization of the fundamental solution is omitted from this kernel.

## Remaining inputs and limits

The solution is represented by a continuous ambient potential u and density f = gⁿ. See `GreenLaws` in `Analysis.lean` for the precise hypotheses. They include strict comparison with C² test functions on compact subballs, upper semicontinuity of the density, C² regularity and semipositivity of the averages, averaged mixed trace inequalities, the submean comparisons and the spherical trace identity in (2.4). Deriving these inputs from a Bedford–Taylor solution and plurisubharmonicity has not been formalized here. The Hölder branch uses a continuous ambient extension of the root. The quadratic branch uses a nonnegative Borel representative of the density root satisfying the corrected ball inequality in (2.7). Deriving this representative and inequality from the distributional Laplacian hypothesis is outstanding.

For iteration, `holder_iteration` requires the preceding laws on the indicated dilates. Its intermediate `BootstrapData` derivative premise is discharged by `green_real_smoothing`. The proof does not establish Lemma A.1 for arbitrary continuous subharmonic functions. The final high-exponent Li–Li–Zhang estimate, the Poisson regularity step of Proposition 4.4 and the smoothness criterion of Błocki–Dinew remain external. Section 4.2 still needs the weak divergence-form supersolution argument, the Harnack inequality itself and passage from the kernel estimates to a bound for the real Hessian of the solution.

The development uses mathlib and `PshLines.FirstPass.MongeAmpere`. The matrix congruence and the Hermitian openness argument adapt the Apache-2.0 KE-ball sources named in [NOTICE.md](NOTICE.md).

## Reproduce the checks

Use Lean 4.33.1 and run these commands from this directory.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

Lake uses the dependency revisions in [lake-manifest.json](lake-manifest.json). [Audit.lean](Audit.lean) checks the axiom dependencies of every declaration in the local library, including private lemmas. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. It also lists selected results by name. See [Verification.txt](Verification.txt) for the verification record.

The formalization was developed with AI assistance. A successful audit checks the formal statements with their stated hypotheses. The connection to the paper and the hypotheses of any conditional result require mathematical review.
