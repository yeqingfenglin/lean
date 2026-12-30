# Corrections and scope of the rigidity statements

The following clarifications to [Chu, Deng, Hao and Li, arXiv:2510.14371v2](https://arxiv.org/pdf/2510.14371v2) leave the statements of Theorems 1.5–1.9 and 6.2 unchanged. The supplementary proofs use the namespace `KahlerRigidity.PaperSupplement`.

## Introduction

We take $X$ connected. For a complete Hermitian metric with compatible complex charts, the [main results](Compactness/Applications/StandardCheck.lean) use [closedness of the fundamental form](Compactness/Applications/ClosedFormCheck.lean) and the respective curvature inequalities on [vectors of type $(1,0)$](Compactness/Applications/CurvatureCheck.lean). The [distance, connection and volume](Compactness/Applications/IntrinsicCheck.lean) all come from the given metric.

For positive integers $n,d$, the discussion in §1.2 just before Theorem 1.7 should use

$$
\dim_{\mathbb C}\mathcal O_d(X)\ge N_3+1,\qquad N_3=\binom{n-1+d}{d}.
$$

This agrees with Theorems 1.8 and 1.9. The [product](KahlerRigidity/CompactFactorSharpness.lean) $\mathbb C^{n-1}\times\mathbb{CP}^1$ attains $N_3$ and fails both conclusions. In Theorem 1.7, fix $c>0$ before choosing the order. A single sufficiently large order satisfying the bound suffices.

[Conjectures 1.2 and 1.3](Compactness/Applications/IntroductoryStatements.lean) provide historical context. The project proves the maximal volume growth case of 1.3. Neither conjecture is assumed in the rigidity proofs.

## Vanishing order, splitting and lifts

**Definitions 2.1–2.3 and Theorem 2.4.** Evaluate all derivatives at the stated point $p_0$. For a global holomorphic function the maximum in Definition 2.1 exists exactly when $f\ne0$, as proved in [OrderCheck](Compactness/Applications/OrderCheck.lean). The zero function vanishes to every order. The earlier `covariantOrder` takes a supremum in $\mathbb N$ and represents the maximum only in the nonzero case. [SectionTwoCorrections](Compactness/Applications/SectionTwoCorrections.lean) defines `orderAt` with values in $\mathbb N\cup\{\infty\}$. Its value is $\infty$ precisely at zero. For each $j$, the inequality $j\le\operatorname{ord}_{p_0} f$ is equivalent to vanishing of every covariant derivative of order less than $j$. For nonzero functions of polynomial growth, [Theorem 2.4](KahlerRigidity/PaperCovariant.lean) bounds the order by the infimum of the admissible nonnegative real exponents. Injectivity of Taylor truncation and the dimension estimate apply to the entire space, including zero.

**Theorem 2.5.** Read “non-trivial” as **nonconstant** and use polynomial growth as in Definition 2.2. The constant $1$ has order and degree zero even on the complete simply connected nonflat curve of Proposition 5.1. A complex line factor there would force flatness. See `constant_counterexample` in [BoundaryCheck](Compactness/Applications/BoundaryCheck.lean).

**Lemma 2.6 and Theorems 2.7–2.8.** The identity $\pi\circ\sigma=\pi$ gives invariance of the lift for any codomain. [Growth under lifting](KahlerRigidity/PaperAuxiliaryCover.lean) holds at every nonnegative real order. The [Euclidean polynomial bound](KahlerRigidity/PaperAuxiliaryEuclidean.lean) uses integral $d\ge0$. The [affine unitary description](KahlerRigidity/PaperAuxiliaryUnitary.lean) concerns biholomorphic isometries of $\mathbb C^n$ onto itself.

## Mixed harmonic dimensions

For Lemma 2.9, let $p$ count complex variables and $q$ real variables. The [dimension formula](KahlerRigidity/PaperAuxiliaryDimension.lean) is

$$
\dim_{\mathbb C}\mathcal E_d =
\begin{cases}
\binom{p+q+d}{d}, & q=0\ \text{or}\ d<2,\\[3pt]
\binom{p+q+d}{d}-\binom{p+q+d-2}{d-2}, & q\ge1,\ d\ge2.
\end{cases}
$$

The partial Laplacian vanishes when $q=0$. For $(p,q,d)=(1,0,2)$ the space has basis $1,z,z^2$ and the printed subtraction gives only $2$. Taking $p=0$ gives Remark 2.10 for $q>0$ and a one-dimensional space of constants for $q=0$.

Apply the [power bounds of Remark 2.11](KahlerRigidity/PaperAuxiliaryBounds.lean) for $q\ge1$ and $d\ge1$. At $d=0$ the harmonic space on $\mathbb R^2$ already has dimension one. For $p=1,q=0$ the dimension $d+1$ exceeds any fixed multiple of $d^0$ for large $d$. [BoundaryCheck](Compactness/Applications/BoundaryCheck.lean) proves both obstructions.

For all $p,q,d\ge0$, the following [bound](Compactness/Applications/SectionTwoCorrections.lean) includes both endpoints.

$$
\dim_{\mathbb C}\mathcal E_d \le
\begin{cases}
(d+1)^p, & q=0,\\[3pt]
2^{p+q}\max(1,d)^{p+q-1}, & q\ge 1.
\end{cases}
$$

For the harmonic space take $p=0$. When $q,d\ge1$ this gives exactly the estimates used in §4.

## Limits in Section 4

**Lemma 4.1.** In the setting of §4, fix comparison maps for a Euclidean limit of rescalings of one noncompact manifold at radii tending to infinity. For $m$-dimensional subspaces $V_i\subseteq\mathcal O_d(X)$, [pass to one common subsequence](Compactness/Applications/SectionFourIdentification.lean). Every member of the $m$-dimensional harmonic limit space is a locally uniform limit of functions in $V_{\varphi(i)}$. In the mixed case one orthogonal identification works for the whole space. No uniqueness is asserted. [Theorem 1.8](Compactness/Applications/SectionFourPaper.lean) deduces noncompactness from the dimension hypothesis and constructs the Euclidean limit in the proof by contradiction.

Take $X=\mathbb C\times\mathbb{CP}^1$ and $V_j=\mathcal O_1(X)$ of dimension two. For $R_j=j+1$ and the affine point $q_0=1$ on the compact factor, use

$$
s_j(z)=(R_j\tau_j(z),q_0),\qquad
\tau_j(z)=
\begin{cases}
z & j\ \text{even},\\
\bar z & j\ \text{odd}.
\end{cases}
$$

After dividing distances by $R_j$, the maps preserve distances and every point lies within $4/R_j$ of the image. Normalize the volume of the unit ball about $(0,q_0)$ to one. The whole sequence then converges in the measured Gromov–Hausdorff sense to the plane with normalized Lebesgue measure.

Every $f_j\in V_j$ restricts to an affine function on the horizontal slice, so $f_j(s_j(z))=a_j+b_j\tau_j(z)$. Pointwise convergence at $0$ and $1$ forces both coefficients to converge. Agreement of the even and odd limits at $\mathrm i$ forces $\lim b_j=0$. Thus only constants occur as limits along the whole sequence. [AlternatingCheck](Compactness/Applications/AlternatingCheck.lean) proves this obstruction for fixed maps, measured convergence and recovery of a two-dimensional space along a subsequence. If the maps can be chosen anew, taking $\tau_j$ to be the identity throughout removes the obstruction. The theorem `aligned_samples` gives $f_j(w,q)=a+bw/R_j$ with pullback exactly $a+bz$ for all $j$.

**Remark 4.2.** For $n\ge1$ the [maximum of the candidate dimensions](KahlerRigidity/PaperLiuThreshold.lean) is $\binom{n+d}{d}-\binom{n+d-2}{d-2}$, with the second term zero for $d<2$. Add one to this maximum for the strict dimension contradiction. At $n=d=2$ the maximum is $5$, the resulting sufficient bound is $6$, and Theorem 1.8 lowers it to $4$.

**Lemma 4.3.** Use $f_i^2\in\mathcal O_{2d}(X)$ on the same subsequence. In the preceding example $f(w,q)=w$ belongs to $\mathcal O_1(X)$ and $f^2$ belongs to $\mathcal O_2(X)$ but lies outside $\mathcal O_1(X)$. See [`square_needs_degree_two`](Compactness/Applications/AlternatingCheck.lean). The span of $f_i^2$ has dimension zero if $f_i=0$. The joint proof gives the harmonicity of the squares used in Lemmas 4.4 and 4.5.

## Section 6

The paper numbers questions separately. [Questions 6.1, 6.2 and 6.3](Compactness/Applications/SectionalQuestions.lean) ask about biholomorphic isometry, maximal volume growth and biholomorphism, respectively, under nonnegative holomorphic sectional curvature. The project formulates `Question_6_1`, `Question_6_2` and `Question_6_3` at each positive integral order and proves all three for $d=1$ or $n=1$. With the original numbering restored, the earlier name `Question_6_3` for the isometry question has changed to `Question_6_1`. The current `Question_6_3` refers to biholomorphism. The general questions remain outside the proved results. [Theorem 6.2](KahlerRigidity/SectionalRigidity.lean) establishes the sharp upper bound and its equality criterion.
