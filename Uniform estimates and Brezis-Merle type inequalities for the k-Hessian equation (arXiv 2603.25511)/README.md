# Uniform estimates and Brezis–Merle type inequalities for the k-Hessian equation

This directory contains Lean 4 proofs related to Jie Deng, Haibin Wang and Bin Zhou, [arXiv:2603.25511v2](https://arxiv.org/abs/2603.25511v2), 28 April 2026. The numbering follows the [v2 PDF](https://arxiv.org/pdf/2603.25511v2). Import `HessianEstimates` to use all modules. The names below are relative to the namespace `HessianEstimates`.

**Scope.** The project gives a partial formalization. It proves several results directly, establishes other results under explicit potential-theoretic inputs, and checks two limitations of the printed statements using smooth Euclidean examples.

## Section 2 and Theorem 1.1

* `Operator` defines `Classical.S` by principal minors of the matrix of the second Fréchet derivative in a coordinate orthonormal basis. `Classical.S_one` identifies it with Mathlib's real Laplacian at order one. The file proves homogeneity of degree k, the corresponding scaling law for its measure, and the integral formula for its mass. The equivalence of the principal-minor definition with the eigenvalue expression for general k is not proved here.
* `Maximum` proves the directional second derivative test at a local maximum and the Laplacian maximum principle. In particular `Classical.nonpositive` derives the sign of zero-boundary admissible potentials on bounded open sets.
* `Capacity` uses increasing approximations of the positive depth −u, allowing an infinite limit. `ComparisonData.capacity_bound` proves (2.1) by comparing against each normalized test, controlling compact sets and passing to the increasing union before taking the supremum. The proof also establishes boundedness of the test masses on each level set.
* `Tails` proves layer-cake bounds including integrability. `BrezisMerle` combines them with (2.1) to obtain the weak endpoint, the strong estimates below it and the exponential estimate. It proves almost-everywhere finiteness and treats zero mass separately.
* `Classical` and `Estimates` instantiate the abstract proof with actual Hessian measures of classical functions. `Classical.subcritical` yields the strong estimate for $1\le p<kn/(n-2k)$. `Classical.critical` gives (1.2) for $n=2k$ with the constants and exponent interval in (1.3). Its proof derives positivity of the mass from positivity of the energy.

**Inputs.** The classical theorems assume the comparison inequality of Theorem 2.2 and Remark 2.3, and the corresponding isocapacitary inequality of Theorem 2.1 for the stated test family. `Classical.Test` uses interior C² functions continuous on the closure with finite mass, valued strictly between −1 and 0 in the domain. Identification of this capacity with a capacity allowing more general tests remains open in this project. For a general singular potential, the approximation, comparison, and compact-set convergence properties of `ComparisonData` are also inputs. Construction and weak continuity of the full Hessian measure theory are outside the proofs.

### The closed upper endpoint of Theorem 1.1(1)

[Page 3](https://arxiv.org/pdf/2603.25511v2#page=3) includes equality at the upper exponent. The tail integral on page 6 then has an integrand proportional to $1/t$. The stronger obstruction is proved by `Endpoint.no_strong_endpoint`, independently of all capacity and comparison inputs.

On the four-dimensional unit ball $B$, take $k=1$, $p=2$, and $a>0$. The family
$$
u_a(x)=\frac1{a+1}-\frac1{a+|x|^2}
$$
is smooth and zero on the sphere. Lean verifies
$$
\Delta u_a=\frac{8a}{(a+|x|^2)^3},\qquad
\int_B\Delta u_a=\frac{8|B|}{(1+a)^2},\qquad
\int_B u_a^2\ge |B|(-\log a-2).
$$
Thus a uniform strong bound fails already at this fixed dimension, order and exponent. The weak endpoint is the distribution estimate `ComparisonData.weak_bound`.

## Section 3 and Theorem 1.2

`de_giorgi` proves Lemma 3.1 for nonnegative decreasing functions with a positive iteration constant. `weighted_holder` and `moment_of_barriers` prove the weighted Hölder estimate and take the approximation limit, allowing the auxiliary functions to vary. `level_mass_le`, `superlevel_bound` and `abp_iteration` turn the nonlinear bound into pointwise control. `Classical.shift_region` proves invariance of the corrected region under the boundary normalization. `Classical.auxiliary_dichotomy` proves the scalar split in (3.2).

`Classical.abp_of_barriers` combines these arguments for the boundary-relative region $u>\sup_{\partial\Omega}u$, with $S_k[-u]>0$. Its hypotheses include convergence of the weighted mass approximations, control and support of the weighted measures, and the pointwise barrier comparisons with uniform weighted Lᵖ control. Solvability and regularity of the auxiliary PDEs and the derivation of those comparisons and Lᵖ bounds remain outside this proof.

### The boundary convention in (1.4)

The set on [page 3](https://arxiv.org/pdf/2603.25511v2#page=3) uses $u>0$ even if the boundary supremum is negative. `Boundary.admissible_weight` checks $\Phi(t)=e^t$ for $n=2$, $k=1$ and $\Lambda=1$. On the unit disk, $u(x)=-M|x|^2$ for $M>0$ has supremum 0, boundary supremum $-M$ and empty positive set. `Boundary.exp_counterexample` proves that fixed constants cannot give (1.4) with this convention. When the boundary supremum is zero, the two region conventions agree.

## Sections 4 and 5

* `Classical.G_mono` proves Lemma 4.1 by Jensen's inequality. `Classical.MeanField.unit_mass`, `entropy_identity` and `functional_identity` prove the normalization following (1.6), the entropy identity, and (4.3) for classical solutions. These use the actual exponential density and Euclidean integrals.
* `Energy` proves the direction of the Gibbs inequality needed in Case 1 and gives quantitative energy bounds. `Classical.MeanField.energy_of_partition_bound` obtains a uniform bound from (5.2), comparison with the zero potential and a fixed positive exponent gap. The variational identities (4.1)–(4.2) over general measures, Theorem 5.1 and the compactness argument giving a limiting weak solution are not formalized.
* `ComparisonData.improved_exponent` and `local_exponential` prove the analytic steps of Corollary 2.4, including dominated convergence of the localization integrals. `Localization` explicitly requires the existence of cutoffs and envelopes and the relevant weighted comparison from Lemma 2.5. The construction of those objects and the mixed Hessian integration by parts argument remain unproved.
* `compact_exponential` obtains a common positive gain in the exponent on a compact set. Given (5.7) for every positive gain, mass at most one and the localization inputs, `concentration` proves that the limiting measure is a Dirac mass at a point of that compact set.

**Theorem 1.3 remains incomplete.** In particular, the assertion (5.7) on [page 14](https://arxiv.org/pdf/2603.25511v2#page=14) concerns the limit itself. Unbounded integrals along a sequence together with almost-everywhere convergence alone do not imply that assertion. A separate argument using the PDE or additional compactness information is required. The logarithmic pole expansion is also outside this formalization.

## Reproduce the checks

Use Lean 4.33.1 and run these commands from this directory.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

Lake uses the dependency revisions in [lake-manifest.json](lake-manifest.json). [Audit.lean](Audit.lean) checks the axiom dependencies of every declaration in the local library, including private lemmas. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. It also lists selected results by name. See [Verification.txt](Verification.txt) for the verification record.

The formalization was developed with AI assistance. A successful audit checks the formal statements with their stated hypotheses. The connection to the paper and the hypotheses of any conditional result require mathematical review.
