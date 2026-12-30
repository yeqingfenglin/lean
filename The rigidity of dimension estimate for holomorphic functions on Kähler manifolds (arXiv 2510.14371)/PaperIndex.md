# Paper index

Numbering follows [Chu, Deng, Hao and Li, arXiv 2510.14371v2](https://arxiv.org/abs/2510.14371v2). The short names below are available from `import RigidityCompactness` in the [combined project](Compactness/). The [proof guide](ProofGuide.md) explains the arguments. [Statement.lean](Compactness/Statement.lean) expands the hypotheses and conclusions of the main applications.

The names `O n p d` and `realGrowth` use a base point $p$. Change of center leaves the growth space unchanged at [integral orders](KahlerRigidity/CheegerColding/MovingCenter.lean) and [real orders](Compactness/Applications/LiuCriterion.lean). The exponent set, degree and growth spectrum are independent of the center. A [parallel complex structure](KahlerRigidity/LiuPluriharmonic.lean) on the complete Riemannian manifold is required to be compatible with the holomorphic charts. [AtlasDimension.lean](KahlerRigidity/AtlasDimension.lean) gives the equality of dimensions. [RealInverse.lean](KahlerRigidity/RealInverse.lean) gives smooth inverse charts.

[Theorems 1.5–1.9 together](Compactness/Applications/LiuCriterion.lean) are available as `paper_main_results`. The [cardinal rank statements](Compactness/Applications/GrowthRank.lean) make finite dimensionality explicit. `rigidity_by_rank` gives Theorems 1.5, 1.6, 1.8 and 1.9 with `Module.rank`. The corresponding version of Theorem 6.2 is `theorem_6_2_rank`. For every real $a\ge 0$, `euclidean_real_growth_eq` gives $O_a(\mathbb C^n)=O_{\lfloor a\rfloor}(\mathbb C^n)$, and `growth_rank_real` proves the sharp upper bound under nonnegative holomorphic sectional curvature.

For the formulation in terms of a closed Kähler form, start with [StandardCheck.lean](Compactness/Applications/StandardCheck.lean) in `KahlerRigidity.PaperSupplement`. The entry points are `from_closed_main` (Theorems 1.5, 1.6, 1.8 and 1.9), `from_closed_large_order` (Theorem 1.7) and `from_closed_sectional` (Theorem 6.2). [ClosedFormCheck.lean](Compactness/Applications/ClosedFormCheck.lean) derives parallelism from `HermitianData.Compatible` and `HermitianData.Closed`. [IntrinsicCheck.lean](Compactness/Applications/IntrinsicCheck.lean) gives `integral_membership`, `real_membership` and the three corresponding results `intrinsic_main`, `intrinsic_large_order` and `intrinsic_sectional` for the distance and connection of the given metric. The supplementary results below use the same namespace.

The index distinguishes the paper's theorems from background conjectures and open questions. Where a printed formula or quantifier needs a qualification, the entry states the version proved in Lean and links to the relevant proof or counterexample.

## 1. Results and background

| Item | Lean entry point | Content |
| --- | --- | --- |
| Definition 1.1 | [`BisectionalLowerBound`](Compactness/Applications/SectionalQuestions.lean), [`ComplexCurvature.bisectional_iff`](Compactness/Applications/CurvatureCheck.lean) | For every lower bound $c$, the formula on the full $(1,0)$ eigenspace agrees with the real tensor formula including both normalization terms. At $c=0$ this gives `NonnegativeBisectional`. |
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

[The optimality theorem](Compactness/Applications/SharpThresholds.lean) states all three least sufficient integer bounds as `sharp_thresholds`. For $n,d\ge 1$ and each $k$, `forcesFlat_iff`, `forcesMaximalVolume_iff` and `forcesBiholomorphism_iff` test universal implications on the class of complete connected Kähler manifolds with nonnegative bisectional curvature.

The sentence immediately before Theorem 1.7 in §1.2 omits the $+1$. We use $\dim O_d\ge N_3+1$ as in Theorems 1.8 and 1.9. The projective product above rules out $\dim O_d\ge N_3$ as a sufficient condition. At $n=d=2$, [`sharp_test`](Compactness/Applications/BoundaryCheck.lean) gives the two largest attained dimensions $6,4$ and verifies both sides of the thresholds $5$ for biholomorphic isometry and $4$ for maximal volume growth and biholomorphism.

## 2. Preliminaries

| Item | Lean entry point | Content |
| --- | --- | --- |
| Definition 2.1 | [`covariantOrder`, `covariantOrder_eq`](KahlerRigidity/PaperCovariant.lean), [`taylor_separates`, `finite_vanishing_order`, `maximum_iff_nonzero`](Compactness/Applications/OrderCheck.lean), [`orderAt`, `covariantVanishing_iff_le_orderAt`](Compactness/Applications/SectionTwoCorrections.lean) | For a holomorphic function on the connected manifold, the natural-number maximum exists exactly when $f\ne 0$. It agrees with the first nonzero Taylor order. The extended value at zero is $\infty$. |
| Definition 2.2 | [`exponents`](KahlerRigidity/Splitting.lean), [`degree_mem_pos`](KahlerRigidity/PaperStatementsGrowth.lean), [`exponents_center_eq`, `degree_center_eq`, `growthSpectrum_center_eq`](Compactness/Applications/LiuCriterion.lean) | Degree is the infimum of the set of nonnegative growth exponents. |
| Definition 2.3 | [`poincareSiegel`, `truncated_remainder`](KahlerRigidity/PaperAuxiliaryOrder.lean) | Truncation as a linear map to Euclidean holomorphic growth functions and the remainder estimate. |
| Theorem 2.4 | [`theorem_2_4_covariant`](KahlerRigidity/PaperCovariant.lean), [`theorem_2_4_in_coordinates`](KahlerRigidity/PaperStatementsOrder.lean), [`theorem_2_4_order`](Compactness/Applications/SectionTwoCorrections.lean) | The order bound $\operatorname{ord}_p f\le\deg f$ applies to nonzero holomorphic functions of polynomial growth. Injectivity and the dimension comparison include the zero function. |
| Theorem 2.5 | [`theorem_2_5_covariant`](KahlerRigidity/PaperCovariant.lean), [`split_of_extremal`](KahlerRigidity/ExtremalSplit.lean), [`nonsplitting_curve`, `constant_counterexample`](Compactness/Applications/BoundaryCheck.lean) | Read “non-trivial” as nonconstant. Equality of order and degree for such a function of polynomial growth gives a complex line factor under the theorem's geometric hypotheses. The constant $1$ has order and degree zero even on a complete simply connected nonflat curve without such a factor. |
| Lemma 2.6 | [`lift_invariant_any_codomain`](Compactness/Applications/OrderCheck.lean), [`lemma_2_6`, `lift_realGrowth`](KahlerRigidity/PaperAuxiliaryCover.lean) | (i) Invariance under every map over the projection holds for functions with arbitrary codomain. (ii) Lifting preserves holomorphic growth at integral and nonnegative real orders. |
| Theorem 2.7 | [`theorem_2_7`](KahlerRigidity/PaperAuxiliaryEuclidean.lean) | A holomorphic growth function on Euclidean space is a polynomial of the indicated degree. |
| Theorem 2.8 | [`theorem_2_8`](KahlerRigidity/PaperAuxiliaryUnitary.lean) | A holomorphic isometry of Euclidean space is unitary affine. |
| Lemma 2.9 | [`lemma_2_9`, `full_space`](KahlerRigidity/PaperAuxiliaryDimension.lean), [`mixed_dimension`](KahlerRigidity/PaperAuxiliary.lean), [`no_real_variables`](Compactness/Applications/BoundaryCheck.lean), [`lemma_2_9_all`](Compactness/Applications/SectionTwoCorrections.lean) | The binomial difference applies for $q>0$. For $q=0$ the whole polynomial space has dimension $\binom{p+d}{d}$. At $(p,q,d)=(1,0,2)$ this gives $3$ where subtraction would give $2$. At $d<2$ all polynomials qualify for every $q$. |
| Remark 2.10 | [`remark_2_10`](KahlerRigidity/PaperAuxiliaryBounds.lean), [`harmonic_dimension_zero`](KahlerRigidity/PaperLiuThreshold.lean), [`remark_2_10_all`](Compactness/Applications/SectionTwoCorrections.lean) | The case $p=0$ gives the real harmonic dimension for $q>0$. For $q=0$ the domain is a point and the dimension is $1$ at every order. |
| Remark 2.11 | [`remark_2_11_i`, `remark_2_11_ii`](KahlerRigidity/PaperAuxiliaryBounds.lean), [`positive_order_needed`, `real_variable_needed`](Compactness/Applications/BoundaryCheck.lean), [`remark_2_11_i_all`, `remark_2_11_ii_all`](Compactness/Applications/SectionTwoCorrections.lean) | For $q,d\ge1$ the two bounds are $2^q d^{q-1}$ and $2^{p+q}d^{p+q-1}$. The all-parameter estimates use $\max(1,d)$ and handle $q=0$ separately. |

## 3. First rigidity

| Item | Lean entry point | Content |
| --- | --- | --- |
| Theorem 3.1 | [`Decomposition.theorem_3_1`](KahlerRigidity/PaperSplitting.lean) | Given a decomposition with $k$ complex Euclidean directions, the dimension hypothesis produces a nonconstant extremal on the residual factor and hence a decomposition with $k+1$ directions. |
| Corollary 3.2 | [`corollary_3_2`](KahlerRigidity/PaperSplitting.lean) | Iteration up to the full dimension. |
| Theorem 3.3 | [`theorem_3_3_by_translation`](KahlerRigidity/PaperDeckRigidityCover.lean) | At the stated threshold the flat universal cover has trivial deck group. In Theorem 1.6, Corollary 3.2 supplies the flat cover. |
| Lemma 3.4 | [`lemma_3_4`](KahlerRigidity/PaperAuxiliaryEuclidean.lean), [`isometry_fixed_point`](KahlerRigidity/PaperAuxiliaryTranslation.lean) | The translation obstruction and its application in the affine unitary case. |

## 4. Second rigidity

| Item | Lean entry point | Content |
| --- | --- | --- |
| Opening of §4.1 | [`dimension_at_infinity`, `section_four_geometry`](Compactness/Applications/SectionFourDimension.lean) | The entire collapsed limit has Hausdorff dimension at most $2n-1$. A regular point with the measured Euclidean diagonal exists in every nonempty open set. The [dimension proof](Compactness/CheegerColding/CollapsedDimension.lean) also covers limits with controlled drift. |
| Lemma 4.1 | [`lemma_4_1_and_4_3`](Compactness/Applications/SectionFourIdentification.lean), [`Alternating.measured`, `Alternating.only_constants`, `Alternating.subsequence_matters`, `Alternating.aligned_samples`](Compactness/Applications/AlternatingCheck.lean) | Given a Euclidean limit of rescalings of one noncompact manifold and varying subspaces $V_i\subseteq O_d(X,p_i)$ of dimension at least $r$, one common subsequence gives an $r$-dimensional harmonic polynomial space. In the mixed range one orthogonal identification works for the whole space. With prescribed comparison maps a limit of this dimension can fail along the full sequence. |
| Remark 4.2 | [`candidate_maximum`, `liuThreshold_eq`, `liuThreshold_gap`](KahlerRigidity/PaperLiuThreshold.lean), [`remark_4_2_via_limits`](Compactness/Applications/SectionFourPaper.lean), [`liu_maximum_test`](Compactness/Applications/BoundaryCheck.lean) | The maximum of the candidate dimensions is $\binom{n+d}{n}-\binom{n+d-2}{n}$ for $n,d\ge 1$. Adding one gives the sufficient threshold. At $n=d=2$ these numbers are $5$ and $6$, respectively. |
| Lemma 4.3 | [`lemma_4_1_and_4_3`](Compactness/Applications/SectionFourIdentification.lean), [`lemma_4_1_real`, `lemma_4_1_mixed`](Compactness/Applications/SectionFourFunctions.lean), [`Alternating.square_needs_degree_two`](Compactness/Applications/AlternatingCheck.lean) | If $f_i$ approximate $f$, their squares belong to $O_{2d}$ and approximate $f^2$ on the same subsequence. The result includes $f=0$ and uses the same mixed coordinates. |
| Lemma 4.4 | [`lemma_4_4`](KahlerRigidity/PaperConjugation.lean) | The real and imaginary parts of an element of the conjugate intersection are constant. |
| Lemma 4.5 | [`lemma_4_5`](KahlerRigidity/PaperConjugation.lean), [`fixed_square_sum`](KahlerRigidity/PaperCoefficientInduction.lean) | A fixed element of the involution is independent of the real variables. Its restriction belongs to the Euclidean holomorphic growth space. |
| Cases 1, 2a and 2b | [`real_space_bound`, `one_real_axis_bound`, `mixed_space_bound`](KahlerRigidity/PaperIntersection.lean) | The conjugate intersection, the one-axis derivative identity and the mixed intersection yield the sharp dimension bound. |

## 5. Examples and 6. Further questions

| Item | Lean entry point | Content |
| --- | --- | --- |
| Proposition 5.1 | [`proposition_5_1`](KahlerRigidity/ExampleConnectionSharpness.lean), [`infinitely_many_sharp_metrics`](KahlerRigidity/ExampleFamily.lean) | Complete nonflat metrics attaining $N_2$. [Parameter separation](KahlerRigidity/ExampleFamilySeparation.lean) distinguishes the metrics up to biholomorphic isometry. |
| Definition 6.1 | [`SectionalLowerBound`, `sectionalLowerBound_iff`](Compactness/Applications/SectionalQuestions.lean), [`ComplexCurvature.sectional_iff`](Compactness/Applications/CurvatureCheck.lean) | The real tensor inequality agrees with the complex $(1,0)$ bound for every $c$ and with the normalized sectional bound on nonzero vectors. |
| Theorem 6.2 | [`theorem_6_2`](KahlerRigidity/SectionalRigidity.lean) | The sharp dimension and equality criterion with nonnegative holomorphic sectional curvature. |
| Question 6.1 | [`Question_6_1`](Compactness/Applications/SectionalQuestions.lean) | Does $N_2+1$ force biholomorphic isometry with $\mathbb C^n$? |
| Question 6.2 | [`Question_6_2`](Compactness/Applications/SectionalQuestions.lean) | Does $N_3+1$ force maximal volume growth? |
| Question 6.3 | [`Question_6_3`](Compactness/Applications/SectionalQuestions.lean) | Does $N_3+1$ force biholomorphism with $\mathbb C^n$? |

Questions have their own counter in §6. Each question above is a proposition at a given positive integral order under nonnegative holomorphic sectional curvature. The proofs `question_6_1_order_one`, `question_6_2_order_one` and `question_6_3_order_one` cover $d=1$ in every dimension. The proofs `question_6_1_curve`, `question_6_2_curve` and `question_6_3_curve` cover $n=1$ at every positive integral order. The general questions remain open here. Theorem 6.2 and Question 6.2 are separate statements.

[An additional estimate](Compactness/Applications/SectionalNullity.lean) applies with nonnegative holomorphic sectional curvature alone. At each point $q$ let $r_q$ be the complex dimension of the span of the zero sectional directions in the chart. For $d\ge 1$, `dimension_le_sectionalNullSpan` gives

$$
\dim_{\mathbb C} O_d(X)\le N_1(n,d-1)+\binom{r_q+d-1}{d}.
$$

Thus $N_2+1$ forces $r_q=n$ everywhere for $n\ge1$. For $1\le d\le n$, $N_3+1$ forces $r_q\ge1$ everywhere.

The combined [dependency audit](Compactness/Audit.lean) checks that the proof terms for the main results use the indicated geometric and analytic steps. The [replay](Compactness/Replay.lean) checks the logical declarations in a fresh kernel environment. These checks apply to the formal statements with the conventions specified above.
