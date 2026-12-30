# The rigidity of dimension estimate for holomorphic functions on Kähler manifolds

This Lean 4 project formalizes the main results of [Jianchun Chu, Jie Deng, Zihang Hao and Jian Li, arXiv:2510.14371v2](https://arxiv.org/abs/2510.14371v2). Numbering follows v2.

The repository owner credits **GPT-6.3 Astra** with completing the Lean formalization of this paper.

**Theorems 1.5–1.9, Proposition 5.1 and Theorem 6.2** are proved. The [joint statement](Compactness/Applications/LiuCriterion.lean) `paper_main_results` gives the sharp upper bound, the equality criterion, the large-order test for volume growth and both rigidity implications for the same metric and growth spaces. Theorem 1.6 uses the splitting and translation arguments of §3. Theorem 1.9 applies the measured compactness proof of Theorem 1.8 and the [uniformization theorem under maximal volume growth](Compactness/Applications/VolumeUniformization.lean).

See [Corrections and scope](Corrections.md) for the necessary qualifications in §§1, 2 and 4, the [fixed-comparison example](Compactness/Applications/AlternatingCheck.lean) for Lemma 4.1 and the independent numbering of the three questions in §6.

## Using the results

For the full development, run Lean from [Compactness/](Compactness/) and use

```lean
import RigidityCompactness

open KahlerRigidity.Liu.ParallelComplexStructure

#check paper_main_results
#check rigidity_theorems
#check rigidity_by_rank
#check growth_rank_real
#check KahlerRigidity.largest_and_second_largest
#check KahlerRigidity.sharp_thresholds
#check theorem_1_6_paper
#check theorem_1_7_all_dimensions
#check theorem_1_7_real
#check dimension_at_infinity
#check section_four_geometry
#check lemma_4_1_and_4_3
#check theorem_1_7_paper
#check theorem_1_8_paper
#check uniformization_of_maximal_volume_growth
#check theorem_1_9

open KahlerRigidity.PaperSupplement

#check from_closed_main
#check from_closed_large_order
#check from_closed_sectional
#check theorem_2_4_order
#check lemma_2_9_all
#check Alternating.subsequence_matters
```

[The formulation via a closed fundamental form](Compactness/Applications/StandardCheck.lean) takes a compatible Hermitian structure, the equation $d\omega=0$, completeness of the intrinsic distance and a curvature inequality on vectors of type $(1,0)$. It derives parallelism and applies the same proofs of the rigidity results. The [order and dimension statements](Compactness/Applications/SectionTwoCorrections.lean) cover the zero function, degree zero and the absence of real variables.

The [cardinal version](Compactness/Applications/GrowthRank.lean) `rigidity_by_rank` proves finite dimensionality for all integral orders, including zero. Its two rigidity implications each require a dimension bound at just one center and one positive order. The first yields a pointed biholomorphic isometry at every center. `growth_rank_real` bounds the cardinal dimension for every nonnegative real order under the sectional curvature hypothesis of Theorem 6.2.

The parent project supports `import KahlerRigidity` for the results and tools that can be built independently of the geometric compactness library. See the [numbered index](PaperIndex.md), [source index](KahlerRigidity/README.md) and [proof guide](ProofGuide.md) for more entry points.

## Results and hypotheses

Write $O_d(X)$ for the [holomorphic functions of growth at most $d$](KahlerRigidity/Manifold.lean). For positive integers $n,d$ the [three thresholds](KahlerRigidity/Jets.lean) are

$$
N_1=\binom{n+d}{d},\qquad
N_2=N_1-\binom{n+d-2}{d-1},\qquad
N_3=\binom{n-1+d}{d}.
$$

| Paper | Lean result | Scope |
| --- | --- | --- |
| Theorems 1.5 and 2.4 | [Sharp bound and equality](KahlerRigidity/MaximalRigidity.lean), [order estimate](KahlerRigidity/CoverLift.lean) | The dimension is at most $N_1$. Equality at any positive integral order is equivalent to a centered biholomorphic isometry with $\mathbb C^n$. The proof uses no splitting assumption. |
| Theorem 1.6 | [Splitting and translation](KahlerRigidity/PaperDeckRigidity.lean), [direct proof](KahlerRigidity/FirstRigidity.lean) | Dimension at least $N_2+1$ forces simple connectivity and a pointed biholomorphic isometry with $\mathbb C^n$. The second proof uses a curvature estimate at contact points. |
| Theorems 2.4 and 2.5 | [Covariant order](KahlerRigidity/PaperCovariant.lean), [extremal splitting](KahlerRigidity/ExtremalSplit.lean) | For a nonzero function the covariant and Taylor orders agree. Equality between order and degree for a nonconstant holomorphic function of polynomial growth on a simply connected manifold splits off a complex line. |
| Theorem 3.1 and Corollary 3.2 | [Factor iteration](KahlerRigidity/PaperSplitting.lean) | The remaining factor after each split is again complete, simply connected and Kähler, with nonnegative bisectional curvature. |
| Theorem 3.3 | [Flat covering](KahlerRigidity/PaperDeckRigidityCover.lean), [deck transformations](KahlerRigidity/PaperAuxiliaryTranslation.lean) | At dimension $N_3+1$ or higher the invariant polynomials force a fixed point for each deck transformation of a flat universal cover. |
| Theorem 1.7 | [Section 4.1 argument](Compactness/Applications/SectionFourPaper.lean), [numerical threshold](KahlerRigidity/Thresholds.lean), [all dimensions and real orders](Compactness/Applications/LiuCriterion.lean) | For each $c>0$ there is an order $d_0$ independent of the center. At any one real $d\ge d_0$, the bound $\dim O_d\ge c d^n$ suffices for maximal volume growth. |
| Theorem 1.8 | [`theorem_1_8`, `uniform_volume_lower`](KahlerRigidity/CheegerColding/DimensionRigidity.lean) | From $\dim_{\mathbb C} O_d(X)\ge N_3+1$ one obtains a single $c>0$ with $\operatorname{Vol}_g B(q,r)\ge c r^{2n}$ for every center and positive radius. The proof uses [sampling on a fixed ball](KahlerRigidity/CheegerColding/MaximalVolume.lean). |
| Theorem 1.8 via Section 4 | [Function spaces](Compactness/Applications/SectionFourPaper.lean), [polynomial comparison](Compactness/Applications/SectionFour.lean), [Jacobian bound](Compactness/Applications/KahlerFamilies.lean) | The paper proof uses one limit space, the square identity, Lemmas 4.4 and 4.5 and the dimensions of the intersections with the conjugate spaces. The other two measured proofs work on the polynomial coefficients. |
| Theorem 1.9 | [Second rigidity](Compactness/Applications/SecondRigidity.lean) | The bound $\dim_{\mathbb C} O_d(X)\ge N_3+1$ gives a bijection $X\to \mathbb C^n$ with holomorphic forward and inverse maps, for every positive integral order. |
| §1.2 and Remark 1.10 | [Intrinsic sharpness](KahlerRigidity/CompactFactorSharpness.lean), [curvature](KahlerRigidity/CompactFactorConnection.lean) | The product with $\mathbb{CP}^1$ has growth dimension $N_3$, admits no biholomorphism with $\mathbb C^n$, and has Riemannian ball volumes at most $C r^{2(n-1)}$. Completeness, nonnegative bisectional curvature, growth spaces and volumes refer to the same global metric. |
| Proposition 5.1 | [Complete Kähler example](KahlerRigidity/ExampleConnectionSharpness.lean) | For $(d-1)/d<\lambda<1$ the dimension is $N_2$ at every center. The metric is complete with nonnegative bisectional curvature and a positive curvature direction at every point. The example is biholomorphic to $\mathbb C^n$ and is not flat. |
| Theorem 6.2 | [Sectional curvature](KahlerRigidity/SectionalRigidity.lean) | The bound and equality in Theorem 1.5 also follow from nonnegative holomorphic sectional curvature. |

[The largest and second largest dimensions](Compactness/Applications/AttainedDimensions.lean) are stated using `IsGreatest`. The Euclidean metric realizes $N_1$ for all orders. After removing that value from the set of attained dimensions, the largest remaining value is $N_2$ for $n,d\ge 1$.

[Optimality](Compactness/Applications/SharpThresholds.lean) is stated with `IsLeast` for each positive $n$ and $d$. The least integer dimension bound forcing a biholomorphic isometry is $N_2+1$. The least bounds for maximal volume growth and for a biholomorphism are both $N_3+1$.

The Kähler data consist of a connected smooth manifold with a complete Riemannian metric, its Levi-Civita connection, an orthogonal parallel complex structure and a compatible complex atlas. The ambient distance is the intrinsic distance. Except for the weaker hypothesis in Theorem 6.2, the main results assume nonnegative holomorphic bisectional curvature. All ball volumes use the Borel volume of that metric. The equality of real dimension and twice the complex dimension [follows from the atlas](KahlerRigidity/AtlasDimension.lean).

The [biholomorphism of the Riemann sphere with the projective line](Compactness/Applications/ProjectiveLine.lean) identifies the compact factor in Remark 1.10 with the lines in $\mathbb C^2$.

The [family of examples](KahlerRigidity/ExampleFamily.lean) realizes the second largest dimension for infinitely many metrics. [Parameter rigidity](KahlerRigidity/ExampleFamilySeparation.lean) shows that two different parameters cannot give biholomorphically isometric metrics.

## Scope and conventions

* [Theorems 1.5–1.9](Compactness/Applications/LiuCriterion.lean) include complex dimension zero. In this case connectedness makes the manifold a single point. Lean uses truncated subtraction of natural numbers, so $N_3=1$ in dimension zero. The hypothesis of Theorems 1.8 and 1.9 would require at least two independent functions, which a point cannot support. The statements on the two greatest values and the three least thresholds require positive dimension.
* In [Theorem 2.4](KahlerRigidity/PaperCovariant.lean) the order estimate is for a nonzero function. The zero function vanishes to every finite order, so there is no greatest such order. Injectivity and the dimension bound apply to the full space.
* Nontriviality in Theorem 2.5 is expressed by nonconstancy. A nonzero constant would give the uninformative equality of two zeros.
* [Lemma 2.9](KahlerRigidity/PaperAuxiliaryDimension.lean) uses the difference of binomial coefficients when the real factor has positive dimension. With no real variables the partial Laplacian vanishes, so the full polynomial dimension applies.
* [Section 4.1](Compactness/Applications/SectionFourDimension.lean) proves the Hausdorff dimension bound $\dim_H Y\le 2n-1$ on the whole collapsed limit at infinity. Every nonempty open subset contains a regular point with a lower-dimensional Euclidean tangent realized by a diagonal sequence on the original manifold.
* [Lemmas 4.1 and 4.3](Compactness/Applications/SectionFourIdentification.lean) extract a common subsequence along a given Euclidean limit of rescalings of one noncompact manifold, as used in §4. The chosen functions and their squares converge along that subsequence. The squares have order at most $2d$. One orthogonal identification works on the entire space in the mixed case. The [coefficient induction](KahlerRigidity/PaperCoefficientInduction.lean) for Lemma 4.5 compares terms of degree $2k$ in the gradient identity.
* [Remark 4.2](KahlerRigidity/PaperLiuThreshold.lean) distinguishes the maximum candidate dimension from the first integer that exceeds it. The $+1$ belongs to the threshold.
* [Questions 6.1–6.3](Compactness/Applications/SectionalQuestions.lean) are proved when $d=1$ or $n=1$. At dimension $N_2+1$ or higher, [the zero sectional directions](Compactness/Applications/SectionalNullity.lean) span every complex tangent space. The general questions and the [two introductory conjectures](Compactness/Applications/IntroductoryStatements.lean) are recorded as propositions. No proof of their full statements is claimed. The [compactness library](CheegerColding.md) supplies the metric results needed in §4.

## Verification

Both Lake projects use [Lean 4.33.1](lean-toolchain). The [manifest](lake-manifest.json) pins the external libraries, including [PoincareLib](https://github.com/frenzymath/PoincareConjecture/tree/62db01af9388dc1d9b56b66d6674f4c09b2318a2) and [PshLines](https://github.com/MingchenXia/pshd-lean/tree/0f659d78f788b34592f4df1d951174ecdc3d88e4). Keep the parent and child directories together. The child uses a relative Lake dependency on the parent.

From the paper directory, run `pwsh -NoProfile -File ./Verify.ps1` with PowerShell 7 to check both projects. The equivalent commands are

```sh
lake build
lake env lean -j1 Audit.lean
lake env lean -j1 Statement.lean
lake env lean -j1 --run Replay.lean
cd Compactness
lake build
lake env lean -j1 Audit.lean
lake env lean -j1 Statement.lean
lake env lean -j1 DependencyCheck.lean
lake env lean -j1 Probe.lean
lake env lean -j1 --run Replay.lean
```

The [dependency check](Compactness/DependencyCheck.lean) tests the transitive references of selected results against earlier conditional reductions. [Probe.lean](Compactness/Probe.lean) prints the hypotheses, definitions and conclusion types for inspection.

The [library tests](Statement.lean) and [combined tests](Compactness/Statement.lean) expand selected hypotheses and conclusions. The [parent audit](Audit.lean) and [combined audit](Compactness/Audit.lean) check every local declaration, including private ones. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. They also trace proof terms to check that the indicated geometric arguments are used. [Kernel replay](Compactness/Replay.lean) starts from external imports only, checks duplicate theorem bodies and replays colliding theorems under fresh names. See the [library record](Verification.txt) and [combined record](Compactness/Verification.txt) for the results.

This work was developed with AI assistance. The Lean checks apply to the formal statements. See the [license](licenses/PoincareLib-LICENSE.txt) and [notices](licenses/PoincareLib-NOTICE.txt) for adapted PoincareLib code.
