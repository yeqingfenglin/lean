# The rigidity of dimension estimate for holomorphic functions on Kähler manifolds

Lean 4 formalization of parts of the [paper by Jianchun Chu, Jie Deng, Zihang Hao and Jian Li](https://arxiv.org/abs/2510.14371v2). Numbering follows v2.

**Theorem 1.8 is proved under the geometric hypotheses stated below. Theorem 1.9 is proved for linear growth.** The general case of Theorem 1.9 and the first rigidity theorem still have additional hypotheses. Start with the [theorem statements](KahlerRigidity/CheegerColding/DimensionRigidity.lean) or the [proof guide](ProofGuide.md).

## Results and hypotheses

Write $O_d(X)$ for the [holomorphic functions of growth at most $d$](KahlerRigidity/Manifold.lean). For integral $d\ge 1$ the [three thresholds](KahlerRigidity/Jets.lean) are

$$
N_1=\binom{n+d}{d},\qquad
N_2=N_1-\binom{n+d-2}{d-1},\qquad
N_3=\binom{n-1+d}{d}.
$$

| Paper | Lean result | Scope |
| --- | --- | --- |
| Theorems 1.5 and 2.4 | [`dimension_le`, `orderBound`](KahlerRigidity/LiuThreeCircle.lean) | The noncompact geometric case gives the sharp upper bound $N_1$ via the three-circle inequality and jets. The curvature assumption here is nonnegative holomorphic sectional curvature. |
| Theorems 1.5–1.6, Corollary 3.2 | [`dimension_gap`](KahlerRigidity/CoverMetric.lean), [`first_rigidity_of_line_splitting`](KahlerRigidity/LineSplitting.lean) | With covering and splitting data, equality at $N_1$ characterizes a biholomorphic isometry with $\mathbb C^n$. The threshold $N_2+1$ already forces this isometry. |
| Theorem 3.3 | [`flat_cover_rigidity`](KahlerRigidity/CoverMetric.lean) | Given a holomorphic locally isometric covering with total space biholomorphically isometric to $\mathbb C^n$, local holomorphic sheets and minimizing segments on the base, the $N_3+1$ threshold forces the base to be simply connected and biholomorphically isometric to $\mathbb C^n$. |
| Theorem 1.8 | [`theorem_1_8`, `uniform_volume_lower`](KahlerRigidity/CheegerColding/DimensionRigidity.lean) | From $\dim_{\mathbb C} O_d(X)\ge N_3+1$ one obtains a single $c>0$ with $\operatorname{Vol}_g B(q,r)\ge c r^{2n}$ for every center and positive radius. The proof uses [sampling on a fixed ball](KahlerRigidity/CheegerColding/MaximalVolume.lean). |
| Theorem 1.8 via Section 4 | [`theorem_1_8_via_compactness`](Compactness/Applications/KahlerFamilies.lean#L127) | The [measured compactness proof](Compactness/README.md) derives maximal volume growth under the same geometric and dimension hypotheses. It constructs the Euclidean limit and proves the dimension drop on the chosen sequence. |
| Theorem 1.9 | [`theorem_1_9_linear`](KahlerRigidity/CheegerColding/LinearUniformization.lean), [`theorem_1_9_of_uniformization`](KahlerRigidity/CheegerColding/DimensionRigidity.lean) | For $d=1$ the threshold is $n+1$ and Lean constructs a biholomorphism with $\mathbb C^n$. The second declaration handles arbitrary $d$ given a uniformization implication. |
| Proposition 5.1 | [`sections_dimension`](KahlerRigidity/ExampleManifold.lean), [`productBisectional_nonneg`](KahlerRigidity/ExampleCurvature.lean) | The complete product length metric has growth-space dimension $N_2$ for $(d-1)/d<\lambda<1$. The curvature calculation uses product coordinates. |

The geometric statements for Theorems 1.8 and 1.9 use a connected manifold of real dimension $m+1=2n$ with a complete smooth Riemannian metric, its Levi-Civita connection, a parallel orthogonal complex structure and a compatible complex atlas. The distance agrees with the intrinsic distance. The holomorphic bisectional curvature is nonnegative. Volume refers to the Borel volume of this same metric. Noncompactness follows from the dimension threshold.

## What remains unfinished

1. **First rigidity and the equality case.** Construct the Riemannian universal cover with the required metric and holomorphic data from the original hypotheses. Derive [`SplitsLine`](KahlerRigidity/LineSplitting.lean) for the residual factors, including preservation of the required factor properties. This is the complex-line splitting step of Theorem 2.5. The iteration and descent are already proved.
2. **Theorem 1.9 for higher growth orders.** Derive a biholomorphism from maximal volume growth and the curvature assumptions. The argument `uniformization` remains explicit. The [Gang Liu project](../Uniformization%20under%20maximal%20volume%20growth%20%28Gang%20Liu%2C%20arXiv%201606.08958%29/) records a stronger target with polynomial-growth coordinates and identifies the missing constructions.
3. **The example in Section 5.** Identify the product-coordinate curvature calculation with the abstract connection and curvature tensor used in the geometric theorems.

## Organization

The [source index](KahlerRigidity/README.md) covers the paper, including the covering argument and sharpness example. [CheegerColding.md](CheegerColding.md) explains the alternative argument using limits. The historical module path `KahlerRigidity.CheegerColding` contains the comparison tools and Kähler applications for this paper. The [general Cheeger–Colding theory](../Cheeger-Colding%20theory/) is a separate Lean project. This package builds without either sibling. The [Compactness subproject](Compactness/README.md) imports this paper library through `..` and includes the geometric modules needed for Section 4. The Liu project imports this package through a relative Lake dependency.

## Verification

Run from this directory with the [pinned toolchain](lean-toolchain) and [dependencies](lake-manifest.json).

```sh
lake build
lake env lean -j1 Audit.lean
```

[Audit.lean](Audit.lean) checks transitive axiom dependencies of all declarations in the 154 modules imported by the root, including private and generated declarations. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. [Verification.txt](Verification.txt) includes the signatures of selected results so their hypotheses can be inspected. An axiom check leaves those hypotheses in place.

To check the second proof of Theorem 1.8, run the [separate checks](Compactness/README.md#verification) from `Compactness/`. The [verification record](Compactness/Verification.txt) covers the geometric modules, the paper modules used by the proof and the application.

This work was developed with AI assistance. The Lean checks apply to the formal statements. See the [license](licenses/PoincareLib-LICENSE.txt) and [notices](licenses/PoincareLib-NOTICE.txt) for adapted PoincareLib code.
