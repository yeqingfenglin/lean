# Paper index

Numbering follows [Chu, Deng, Hao and Li, arXiv 2510.14371v2](https://arxiv.org/abs/2510.14371v2). The short names below are available from `import RigidityCompactness` in the [combined project](Compactness/). The [proof guide](ProofGuide.md) explains the arguments. [Statement.lean](Compactness/Statement.lean) expands the hypotheses and conclusions of the main applications.

The names `O n p d` and `realGrowth` use a base point $p$. Change of center leaves the growth space unchanged at [integral orders](KahlerRigidity/CheegerColding/MovingCenter.lean) and [real orders](Compactness/Applications/LiuCriterion.lean). The exponent set, degree and growth spectrum are independent of the center. A [parallel complex structure](KahlerRigidity/LiuParallel.lean) on the complete Riemannian manifold is required to be compatible with the holomorphic charts. [AtlasDimension.lean](KahlerRigidity/AtlasDimension.lean) gives the equality of dimensions. [RealInverse.lean](KahlerRigidity/RealInverse.lean) gives smooth inverse charts.

[Theorems 1.5–1.9 together](Compactness/Applications/LiuCriterion.lean) are available as `paper_main_results`. The [cardinal rank statements](Compactness/Applications/GrowthRank.lean) make finite dimensionality explicit. `rigidity_by_rank` gives Theorems 1.5, 1.6, 1.8 and 1.9 with `Module.rank`. The corresponding version of Theorem 6.2 is `theorem_6_2_rank`. For every real $a\ge 0$, `euclidean_real_growth_eq` gives $O_a(\mathbb C^n)=O_{\lfloor a\rfloor}(\mathbb C^n)$, and `growth_rank_real` proves the sharp upper bound under nonnegative holomorphic sectional curvature.

## 1. Results and background

| Item | Lean entry point | Content |
| --- | --- | --- |
| Definition 1.1 | [`BisectionalLowerBound`](Compactness/Applications/SectionalQuestions.lean) | The Hermitian pairing, both normalization terms and the equivalence with `NonnegativeBisectional` for lower bound zero. |
| Conjecture 1.2 | [`FrankelStatement`](Compactness/Applications/IntroductoryStatements.lean) | Statement only. The target is the [projectivization of $\mathbb C^{n+1}$](Compactness/Applications/ProjectiveCharts.lean) with its [compact Hausdorff topology](Compactness/Applications/ProjectiveCompact.lean). |
| Conjecture 1.3 | [`YauStatement`](Compactness/Applications/IntroductoryStatements.lean) | Statement and two sufficient conditions. The proof of [uniformization under maximal volume growth](Compactness/Applications/VolumeUniformization.lean) works with nonnegative bisectional curvature. |
| Definition 1.4 | [`holomorphicAlgebra`, `O`](KahlerRigidity/Manifold.lean), [`realGrowth`](KahlerRigidity/GrowthExponentBasic.lean), [`realGrowth_center_eq`](Compactness/Applications/LiuCriterion.lean) | Holomorphic functions, integral and real growth orders. |
| Theorem 1.5 | [`theorem_1_5`](KahlerRigidity/MaximalRigidity.lean) | Sharp bound and both implications in the equality criterion. |
| Dimension gap in §1.1 | [`largest_and_second_largest`](Compactness/Applications/AttainedDimensions.lean) | The maximum of the set of attained dimensions is $N_1$. After deleting this value the maximum is $N_2$. Both bounds have witnesses in the same geometric class. |
| Theorem 1.6 | [`theorem_1_6_paper`](KahlerRigidity/PaperDeckRigidity.lean), [`theorem_1_6`](KahlerRigidity/FirstRigidity.lean) | The proof by splitting and translation and an independent proof by curvature at points of contact. |
| Theorem 1.7 | [`theorem_1_7_paper`](Compactness/Applications/SectionFourPaper.lean), [`theorem_1_7_all_dimensions`, `liu_criterion_iff`](Compactness/Applications/LiuCriterion.lean) | Section 4.1 at integral and real orders, including the point case. The fixed-order criterion is exact in positive dimension. A single sufficiently large order suffices for each fixed $c>0$. |
| Theorem 1.8 | [`theorem_1_8_paper`](Compactness/Applications/SectionFourPaper.lean) | Maximal volume growth from $N_3+1$ using the common limit space and the three cases of §4.2. [The fixed-ball proof](KahlerRigidity/CheegerColding/DimensionRigidity.lean) also gives a uniform lower bound over all centers. |
| Theorem 1.9 | [`theorem_1_9`](Compactness/Applications/SecondRigidity.lean) | Biholomorphism with affine space under the same dimension threshold. |
| Example in §1.2 and Remark 1.10 | [`intrinsic_sharpness`](KahlerRigidity/CompactFactorSharpness.lean), [`projective_line_equivalence`](Compactness/Applications/ProjectiveLine.lean) | $\mathbb C^{n-1}\times\mathbb{CP}^1$ has growth dimension $N_3$ and fails both conclusions. The compact factor used in the metric construction is biholomorphic to the space of complex lines in $\mathbb C^2$. |

[The optimality theorem](Compactness/Applications/SharpThresholds.lean) states all three least sufficient integer bounds as `sharp_thresholds`. For each $k$, `forcesFlat_iff`, `forcesMaximalVolume_iff` and `forcesBiholomorphism_iff` test universal implications on the class of complete connected Kähler manifolds with nonnegative bisectional curvature.

## 2. Preliminaries

| Item | Lean entry point | Content |
| --- | --- | --- |
| Definition 2.1 | [`covariantOrder`, `covariantOrder_eq`](KahlerRigidity/PaperCovariant.lean) | The order from covariant derivatives agrees with the first nonvanishing Taylor order for a nonzero function. |
| Definition 2.2 | [`exponents`](KahlerRigidity/Splitting.lean), [`degree_mem_pos`](KahlerRigidity/PaperStatementsGrowth.lean), [`exponents_center_eq`, `degree_center_eq`, `growthSpectrum_center_eq`](Compactness/Applications/LiuCriterion.lean) | Degree is the infimum of the set of nonnegative growth exponents. |
| Definition 2.3 | [`poincareSiegel`, `truncated_remainder`](KahlerRigidity/PaperAuxiliaryOrder.lean) | Truncation as a linear map to Euclidean holomorphic growth functions and the remainder estimate. |
| Theorem 2.4 | [`theorem_2_4_covariant`](KahlerRigidity/PaperCovariant.lean), [`theorem_2_4_in_coordinates`](KahlerRigidity/PaperStatementsOrder.lean) | The order of a nonzero function is bounded by its degree. Injectivity and the dimension comparison hold on the whole space. |
| Theorem 2.5 | [`theorem_2_5_covariant`](KahlerRigidity/PaperCovariant.lean), [`split_of_extremal`](KahlerRigidity/ExtremalSplit.lean) | A nonconstant extremal splits off one complex line. A nonzero constant has order and degree zero, so it would give no splitting information. |
| Lemma 2.6 | [`lemma_2_6`](KahlerRigidity/PaperAuxiliaryCover.lean) | Invariance of lifts and preservation of growth. |
| Theorem 2.7 | [`theorem_2_7`](KahlerRigidity/PaperAuxiliaryEuclidean.lean) | A holomorphic growth function on Euclidean space is a polynomial of the indicated degree. |
| Theorem 2.8 | [`theorem_2_8`](KahlerRigidity/PaperAuxiliaryUnitary.lean) | A holomorphic isometry of Euclidean space is unitary affine. |
| Lemma 2.9 | [`lemma_2_9`](KahlerRigidity/PaperAuxiliaryDimension.lean), [`mixed_dimension`](KahlerRigidity/PaperAuxiliary.lean) | The kernel dimension of the partial Laplacian. If no real variable is present its kernel is the entire polynomial space. |
| Remarks 2.10 and 2.11 | [`remark_2_10`, `remark_2_11_i`, `remark_2_11_ii`](KahlerRigidity/PaperAuxiliaryBounds.lean) | Purely real dimension and explicit bounds at every positive order. |

## 3. First rigidity

| Item | Lean entry point | Content |
| --- | --- | --- |
| Theorem 3.1 | [`Decomposition.theorem_3_1`](KahlerRigidity/PaperSplitting.lean) | From a product with $k$ Euclidean factors, use an extremal on the residual factor to split off the next line. |
| Corollary 3.2 | [`corollary_3_2`](KahlerRigidity/PaperSplitting.lean) | Iteration up to the full dimension. |
| Theorem 3.3 | [`theorem_3_3_by_translation`](KahlerRigidity/PaperDeckRigidityCover.lean) | Triviality of the deck group of a flat cover at the stated threshold. |
| Lemma 3.4 | [`lemma_3_4`](KahlerRigidity/PaperAuxiliaryEuclidean.lean), [`isometry_fixed_point`](KahlerRigidity/PaperAuxiliaryTranslation.lean) | The translation obstruction and its application in the affine unitary case. |

## 4. Second rigidity

| Item | Lean entry point | Content |
| --- | --- | --- |
| Opening of §4.1 | [`dimension_at_infinity`, `section_four_geometry`](Compactness/Applications/SectionFourDimension.lean) | The entire collapsed limit has Hausdorff dimension at most $2n-1$. A regular point with the measured Euclidean diagonal exists in every nonempty open set. The [dimension proof](Compactness/CheegerColding/CollapsedDimension.lean) also covers limits with controlled drift. |
| Lemma 4.1 | [`lemma_4_1_and_4_3`](Compactness/Applications/SectionFourIdentification.lean) | The same real limit space has the mixed-coordinate description after one orthogonal identification. The input consists of varying subspaces on rescalings of one manifold. |
| Remark 4.2 | [`liuThreshold_eq`, `liuThreshold_gap`](KahlerRigidity/PaperLiuThreshold.lean), [`remark_4_2_via_limits`](Compactness/Applications/SectionFourPaper.lean) | The maximal candidate dimension, the first integer above it and the gap to the improved threshold. The $+1$ is applied after taking the maximum. |
| Lemma 4.3 | [`lemma_4_1_real`, `lemma_4_1_mixed`](Compactness/Applications/SectionFourFunctions.lean) | The squares use the same approximants and subsequence. Their growth order is bounded by $2d$, including the zero function. |
| Lemma 4.4 | [`lemma_4_4`](KahlerRigidity/PaperConjugation.lean) | The real and imaginary parts of an element of the conjugate intersection are constant. |
| Lemma 4.5 | [`lemma_4_5`](KahlerRigidity/PaperConjugation.lean), [`fixed_square_sum`](KahlerRigidity/PaperCoefficientInduction.lean) | A fixed element of the involution is independent of the real variables. Its restriction belongs to the Euclidean holomorphic growth space. |
| Cases 1, 2a and 2b | [`real_space_bound`, `one_real_axis_bound`, `mixed_space_bound`](KahlerRigidity/PaperIntersection.lean) | The conjugate intersection, the one-axis derivative identity and the mixed intersection yield the sharp dimension bound. |

## 5. Examples and 6. Further questions

| Item | Lean entry point | Content |
| --- | --- | --- |
| Proposition 5.1 | [`proposition_5_1`](KahlerRigidity/ExampleConnectionSharpness.lean), [`infinitely_many_sharp_metrics`](KahlerRigidity/ExampleFamily.lean) | Complete nonflat metrics attaining $N_2$. [Parameter separation](KahlerRigidity/ExampleFamilySeparation.lean) distinguishes the metrics up to biholomorphic isometry. |
| Definition 6.1 | [`SectionalLowerBound`, `sectionalLowerBound_iff`](Compactness/Applications/SectionalQuestions.lean) | The unnormalized tensor bound is equivalent to the normalized sectional bound on nonzero vectors. |
| Theorem 6.2 | [`theorem_6_2`](KahlerRigidity/SectionalRigidity.lean) | The sharp dimension and equality criterion with nonnegative holomorphic sectional curvature. |
| Questions 6.3, 6.4 and 6.5 | [`Question_6_3`, `Question_6_4`, `Question_6_5`](Compactness/Applications/SectionalQuestions.lean) | Statements at a given order. All three are proved for $d=1$ at arbitrary dimension and for $n=1$ at every positive order. The general questions remain outside the proved claims. |

[An additional estimate](Compactness/Applications/SectionalNullity.lean) applies with nonnegative holomorphic sectional curvature alone. At each point $q$ let $r_q$ be the complex dimension of the span of the zero sectional directions in the chart. For $d\ge 1$, `dimension_le_sectionalNullSpan` gives

$$
\dim_{\mathbb C} O_d(X)\le N_1(n,d-1)+\binom{r_q+d-1}{d}.
$$

Thus $N_2+1$ forces $r_q=n$ everywhere for $n\ge1$. For $1\le d\le n$, $N_3+1$ forces $r_q\ge1$ everywhere.

The combined [dependency audit](Compactness/Audit.lean) checks that the proof terms for the main results use the indicated geometric and analytic steps. The [replay](Compactness/Replay.lean) checks the logical declarations in a fresh kernel environment. These checks apply to the formal statements with the conventions specified above.
