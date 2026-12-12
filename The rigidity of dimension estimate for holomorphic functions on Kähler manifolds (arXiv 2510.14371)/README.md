# Dimension rigidity for holomorphic functions of polynomial growth

This is a partial Lean formalization of [Chu, Deng, Hao and Li, arXiv:2510.14371v2](https://arxiv.org/abs/2510.14371v2). The numbering follows the [March 2026 paper](https://arxiv.org/pdf/2510.14371v2). The namespace is `KahlerRigidity`.

**The main geometric theorems remain conditional.** The project proves the analytic, algebraic and covering arguments below. It does not derive the required geometric inputs from completeness and nonnegative holomorphic bisectional curvature.

The main entry points are [Biholomorphic.lean](KahlerRigidity/Biholomorphic.lean), [Manifold.lean](KahlerRigidity/Manifold.lean) and [Sharpness.lean](KahlerRigidity/Sharpness.lean).

## Results checked in Lean

| Paper | Lean declarations | Scope |
| --- | --- | --- |
| Definition 1.4, Lemma 2.6 | `O`, `growthSpace`, `pullbackMap`, `pullback_injective`, `lift_invariant` | Integer-order polynomial growth, deck invariance, growth preservation and injective lift under a surjective nonexpanding projection preserving the function algebras. |
| Section 1.2 | `compactFactorEquiv` | A compact preconnected complex manifold factor leaves the growth space unchanged for the max product metric. |
| Theorem 2.7 | `polynomial_of_growth` | Every entire function on finite-dimensional complex coordinate space with growth at most d is a multivariate polynomial of total degree at most d. The proof uses Cauchy estimates along lines and expands the multilinear derivatives in a coordinate basis. |
| Lemma 2.9 | `laplace_surjective`, `harmonic_dimension`, `lap_zero_of_degree_lt_two` | Exact dimension of the kernel of the formal partial Laplacian when at least one real variable is present. This restriction matters because the Laplacian with no real variables is zero. |
| Theorem 3.1 | `exists_vanishing_jet`, `coefficient_growth`, `exists_extremal_coefficient`, `ProductCoordinates.hasExtremal_of_dim` | The large dimension gives a common kernel vector for the lower and pure flat jets. Evaluation functionals and dilation give the sharp coefficient growth bound. Under the Taylor order estimate on the residual factor, the resulting nonzero function has positive order equal to the infimum of its real growth exponents. |
| Theorem 2.8 and Theorem 3.3 | `affine_of_holomorphic_lift`, `affine_deck_bound`, `flat_cover_injective`, `flat_cover_simply_connected` | For a covering by complex coordinate space with the stated analytic and metric bounds, the dimension threshold forces singleton fibres. Liouville’s theorem on translation differences gives the affine description of each lift. |
| Section 3.2 | `HasHolomorphicSheets`, `holomorphic_lift` | A continuous lift through a projection admitting local holomorphic inverse branches is holomorphic whenever its projection is holomorphic. |
| Lemma 4.3 and Section 4.2 | `Approximates.square`, `LiuLimit.harmonic_square`, `harmonic_space_bound` | Passing to squares doubles the growth order. If each polynomial and its square are harmonic in the real variables, restriction to one real coordinate hyperplane is injective. This proves the sharp dimension bound directly, without the case split or the conjugation argument in Lemmas 4.4 and 4.5. |
| Proposition 5.1(ii) | `weightedEquiv`, `weighted_dimension` | For $(d-1)/d < λ < 1$, the entire functions with growth bounded by a constant times $\max(1, |z_1|^λ, \lVert z'\rVert_\infty)^d$ have dimension $N_2$. The proof identifies the full function space with the permitted monomial support. |

## Geometric inputs still required

* **Theorem 1.6 and Corollary 3.2.** `iterate_splitting` and `first_rigidity` use a chosen covering, its quotient metric properties, function algebras, Taylor coefficient maps satisfying `OrderBound` (Theorem 2.4), and the geometric splitting step (Theorem 2.5). The result of `first_rigidity` is a Euclidean isometry with analytic pullbacks of the given algebra. The stronger result `biholomorphic_isometry` works with the full holomorphic algebra. Assuming the projection and the charts supplied by the final splitting are locally biholomorphic, it proves that the same isometry and its inverse are holomorphic. The deck transformations are derived in the proof.
* **Theorems 1.8 and 1.9.** `volume_growth_of_limit_alternative` and `second_rigidity_of_limit_alternative` assume that failure of maximal volume growth supplies `LiuLimit`. This includes same-dimension polynomial limits, common comparison maps and harmonicity of limits at orders d and 2d. Cheeger–Colding convergence and the geometric limit theorem in Lemma 4.1 are external. The biholomorphic conclusion also uses the Liu or Lee–Tam uniformization implication. The metric, measure and complex atlas are supplied separately.
* **Proposition 5.1.** Curvature, completeness and the distance asymptotics for the displayed Kähler metric have not been formalized. The exact dimension result concerns the weighted growth model.

## Reproduce the checks

Use Lean 4.33.1 and run these commands from this directory.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

Lake uses the dependency revisions in [lake-manifest.json](lake-manifest.json). [Audit.lean](Audit.lean) checks the axiom dependencies of every declaration in the local library, including private lemmas. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. It also lists selected results by name. See [Verification.txt](Verification.txt) for the verification record.

The formalization was developed with AI assistance. A successful audit checks the formal statements with their stated hypotheses. The connection to the paper and the hypotheses of any conditional result require mathematical review.
