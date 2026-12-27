# Rough density and the interior $C^{1,1}$ estimate

[Theorem 1.2](https://arxiv.org/html/2611.41865v1#S1) · [Green averages](https://arxiv.org/html/2611.41865v1#S2) · [Section 4](https://arxiv.org/html/2611.41865v1#S4) · [Lean statement](PDEWeak/RoughTheorem.lean) · [Audit record](Verification.txt)

The result here is Theorem 1.2 of Deng, Hu, Huang, Liu, Sheng and Zhang, arXiv:2611.41865v1. The separate [Hölder proof](ProofGuide.md) uses a theorem of Li, Li and Zhang with the same number. The rough estimate does not invoke that theorem.

## Reading the statements

The main declaration is `PDEWeak.interior_c11_theorem_1_2`. For $n\ge2$, $1-2/n<\alpha\le1$, $U\ge0$, $m>0$, $L\ge0$ and a real upper bound $M$ for the mean of $g=f^{1/n}$, it chooses $C>0$ **before** the centre $o$, the potential $u$ and the density $f$. Here $B_r=B_r(o)\subset\mathbb C^n$. All derivatives in the norms are real derivatives.

| Paper data | Lean interpretation |
| --- | --- |
| $u$ is plurisubharmonic and $C^{1,\alpha}$ on $B_2$ | `PlurisubharmonicOn`, `ContDiffOn ℝ 1` and [`c1HolderNorm`](PDEWeak/LLZNorm.lean) at most $U$. The norm adds the suprema of $|u|$ and $\lVert Du\rVert$ and the Hölder seminorm of $Du$. |
| $\det (u_{i\bar j})=f$ in the Bedford–Taylor sense | [`HasDeterminantDensity`](PDEWeak/RoughTheorem.lean) is equality on all Borel sets. The library convention is $\operatorname{topMeasure}(u)(E)=(n!/\pi^n)\int_{E\cap B_2} f\,dV$. The [smooth case](PDEWeak/BedfordTaylor.lean) fixes the conversion factor. |
| $f\in L^1(B_2)$ | `IntegrableOn f (ball o 2) volume`. The signed integral in the measure identity and positivity of the measure imply $f\ge0$ a.e. The lemma `btSolution_iff_determinant_density` proves equivalence with the local approximation formulation. |
| $g\ge m$ a.e. and $\Delta_e g\ge-L$ | `root f z = f z ^ (n:ℝ)⁻¹`. The predicate `InteriorCMA.Density.Lower` tests against every smooth nonnegative $\psi$ with $\operatorname{supp}\psi\subset B_2$. This closed support is automatically compact. The inequality is $-L\int\psi\le\int g\Delta_e\psi$. |
| Dependence on the mean of $g$ | `⨍ z in ball o 2, root f z` is at most $M$. One can take the actual mean. |
| Conclusion | `ContDiffOn ℝ 1 u (ball o 1)` and `c1HolderNorm u (ball o 1) 1 ≤ ENNReal.ofReal C`. In particular, $\lVert Du(y)-Du(x)\rVert\le C\lVert y-x\rVert$ on $B_1$. |

The [full norm formulation](PDEWeak/RoughFullNorm.lean) uses `BTSolution`. The [gradient formulation](PDEWeak/RoughEstimate.lean) accepts separate bounds for the potential and the initial gradient seminorm. Although Lean represents functions by maps on the ambient vector space, the theorem imposes no boundary condition and no assumption on exterior values. The proof [extends the potential](PDEWeak/InteriorExtensions.lean) from the open ball when needed and transports the conclusion back by local equality.

## Green averages and the mixed inequality

Write $G_tu=(2/t^2)\int_0^t s\,\bigl(|B_s|^{-1}\int_{B_s}u(\cdot+y)\,dy\bigr)\,ds$, $Q_tu=G_tu-u$ and $H_t=H_{\mathbb C}(G_tu)$. The proof first works in distributions, then averages. For a constant Hermitian $A>0$ with $\det A=1$, let $T_A\psi=\operatorname{Re}\operatorname{tr}(A H_{\mathbb C}\psi)$. The result used from the mixed Monge–Ampère inequality is precisely

$$
n\int g\psi\le\int u\,T_A\psi
\qquad(\psi\in C_c^\infty(B_2),\quad\psi\ge0).
$$

[`BTSolution.mixed_distribution`](PDEWeak/RoughMixedDistribution.lean) proves this case with just continuity of $u$ on $B_2$ in addition to the weak equation and integrability. This is the test against the quadratic potential with Hessian $A^{-1}$ in the paper. The argument does not require a general mixed inequality for two arbitrary rough potentials.

1. Fix a bounded measurable $b\ge0$ with $b^n\le f$ a.e. and approximate $b$ by bounded smooth nonnegative $b_j$. Solve for [corrections](PDEWeak/RoughMixedCorrection.lean) with density $(b_j^n-b^n)_+$. The [unit ball construction](PDEWeak/RoughMixedBall.lean) passes the smooth Dirichlet ABP estimate to the limit. The defects tend to zero in $L^2$, so the corrections tend to zero uniformly. [Superadditivity](PDEWeak/RoughMixedAdd.lean) makes each corrected potential a subsolution for $b_j^n$.
2. [Upper tests](PDEWeak/RoughMixedTests.lean) and the affine [mixed coordinates](PDEWeak/MixedCoordinates.lean) give the lower bound on small [ellipsoidal spherical means](PDEWeak/RoughMixedSphere.lean), uniformly on the test support. In these coordinates the real Laplacian is $4T_A$. [Moving the symmetric difference to the test](PDEWeak/RoughMixedEllipsoid.lean) by translation and Fubini gives the limit $\int u T_A\psi/n$. The argument uses second derivatives only on the test side.
3. First shrink the ellipsoid, then [send the comparison error to zero](PDEWeak/RoughMixedLimit.lean). [Pass to the limit](PDEWeak/RoughMixedBounded.lean) in the corrections and the bounded roots. Finally take $b=\min(g,j)$ using a nonnegative measurable representative and remove the truncation by dominated convergence.
4. Apply the resulting inequality to [the Green average of a test](PDEWeak/RoughMixedTestGreen.lean). It stays smooth and nonnegative, has the required enlarged support and commutes with $T_A$. [Green duality](PDEWeak/RoughMixedDual.lean) and [two integrations by parts](PDEWeak/RoughMixedPair.lean) give [the pointwise estimate](PDEWeak/RoughMixedFromDistribution.lean) for bounded roots. For general roots the test with $A=I$ bounds the radial integrals of the truncations. [Fatou's lemma](PDEWeak/RoughMixedGreen.lean) gives finiteness, then dominated convergence gives [`mixed_with_integrability`](PDEWeak/RoughMixed.lean). This works for every a.e. representative.

Thus $T_A(G_tu)\ge nG_tg$ on every compactly contained Green ball. The [determinant trace formula](PDEWeak/RoughGreenMatrix.lean) realizes the infimum as a minimum. The [Green lemma](PDEWeak/RoughGreen.lean) includes plurisubharmonicity of $G_tu$, the spherical identity and the pointwise estimates with the precise upper semicontinuous representative $\tilde g$. In particular,

$$
(\det H_t)^{1/n}\ge G_tg\ge\tilde g-\frac{L}{8(n+1)}t^2,\qquad G_tg\ge m.
$$

The representative agrees a.e. with the root. The lower test in the contact argument uses upper semicontinuity of $\tilde g^n$. No such pointwise property is imposed on the input $f$.

## Section 4.1

### Proposition 4.1. The fixed auxiliary radius

Put $\delta=1-\alpha$, so $2-n\delta>0$. Let $K\ge1$ control $Q_tu\le Kt^{2-\delta}$ and $H_t\le Kt^{-\delta}I$. The lower bound on the determinant gives $H_t\ge\kappa t^{(n-1)\delta} I$, where $\kappa=\min(1,m^n)K^{1-n}$. For $0<\theta<1$ the [choice of radius](PDEWeak/RoughContactRadius.lean) is exactly

$$
h=\left(\frac{\theta\kappa}{4K}\right)^{1/(2-n\delta)}.
$$

[`Bounds.unit`](PDEWeak/RoughContactUnit.lean) first treats $h\le t$. For $t<h$, let $N=\sup_{B_1}Q_tu$. The case $N\le t^2$ is immediate. Otherwise use $a=4N/(\kappa h^{(n-1)\delta})$ and maximize $Q_tu+aQ_hu-2N|z-o|^2$. The proof accepts a general upper bound for the error, which it clips to the available $Kt^{2-\delta}$. This leaves the true supremum unchanged.

At the interior contact, the [lower test](PDEWeak/RoughContactTouch.lean) gives a positive definite matrix $P$ with $\det P\le\tilde g^n$ and $(1+a)P\ge H_t+2NI$. The [trace comparisons](PDEWeak/RoughContactTrace.lean) and the [inverse trace bound](PDEWeak/RoughContactInverse.lean) control the largest eigenvalue of $P$. The [contact estimate](PDEWeak/RoughContactPoint.lean) then controls the trace of $H_t$. The spherical identity $Q_tu\le t^2\operatorname{tr}(H_t)/n$ finishes the estimate.

[`proposition_4_1`](PDEWeak/RoughContactPropositions.lean) uses the open-ball supremum and the mean on $B_2$. The [power estimate](PDEWeak/RoughContactDependence.lean) gives $C_\theta\le C_{\theta,0}K^{2(n-1)^2/(2-n\delta)}$. In [`unitBallConstantDependence`](PDEWeak/RoughContactSup.lean) the prefactor depends on $\sup_{B_1}\tilde g$ as in the proof. The latter file shows that the same supremum bounds the precise representative on the closed ball.

### Proposition 4.2. Rescaling

For $\overline B_r(p)\subset B_1$, take $a=r/2$ and $v(x)=a^{-2}u(p+ax)$. The local equation is transported by [`BTSolution.zoom`](PDEWeak/LLZScaleBT.lean), and [`lower_chart`](PDEWeak/RoughLocal.lean) gives the bound $-a^2L$. The [rescaled root](PDEWeak/RoughContactRoot.lean) can use a uniform bound from the large ball. For small scales the gradient seminorm acquires $a^{-\delta}$. The [power calculation](PDEWeak/RoughContactPowers.lean) and [two ranges of scales](PDEWeak/RoughContactLocal.lean) give [`proposition_4_2`](PDEWeak/RoughContactPropositions.lean),

$$
Q_tu(p)\le\theta\sup_{B_r(p)}Q_tu+C_\theta r^{-\gamma}t^2,
\qquad \gamma=\frac{2(n-1)^2\delta}{2-n\delta}.
$$

### Proposition 4.3. Absorption and the Laplacian

[`Bounds.center`](PDEWeak/RoughContactOrigin.lean) treats $\delta=0$ directly. Otherwise it applies the weighted maximum argument to $(1-|z-o|)^\gamma Q_tu$ and absorbs the local supremum with $\theta=2^{-\gamma-1}$. [Mass scaling](PDEWeak/RoughContactMass.lean) controls the rescaled mean. The [interior estimate](PDEWeak/RoughContactInterior.lean) with $a=1/2$ gives [`proposition_4_3`](PDEWeak/RoughContactLaplacian.lean) on the entire $B_1$, including $t=1/2$,

$$
0\le Q_tu\le Ct^2,\qquad 0\le\Delta_e u\le 8(n+1)C.
$$

The second conclusion is `LaplacianDensity`, which supplies a bounded density representing the distributional Laplacian. The factor comes from symmetry of $G_t$ and $Q_t\psi/t^2\to\Delta_e\psi/[8(n+1)]$ on smooth tests. The [localized estimate](PDEWeak/RoughLaplacian.lean) works on every concentric $B_r$ with $r<2$.

### Proposition 4.4. Local Sobolev regularity

[`BTSolution.rough_interior_W2p`](PDEWeak/RoughPoissonLocal.lean) gives weak derivatives in every finite $L^p$ for $1\le p<\infty$ on smaller balls. The paper invokes the interior Poisson estimate. The Lean proof constructs each weak second derivative using the [dual energy estimate](PDEWeak/RoughPoissonEnergy.lean). It proves the [harmonic mean identity](PDEWeak/RoughPoissonMean.lean) for the harmonic part, estimates [mean oscillation](PDEWeak/RoughPoissonBMO.lean) and applies [John–Nirenberg](PDEWeak/RoughPoissonJN.lean) for all finite moments. The [space definition](PDEWeak/RoughPoissonSpace.lean) records the integral identities and integrability. The pre-linearization estimate is independent of the final Lipschitz bound.

## Section 4.2

### Weak complex Hessian and cofactors

On $B_{3/2}$ use $a=1/4$ in the translated estimate. This gives $0\le v_t=Q_tu/t^2\le C$ for $0<t\le1/8$. A slightly larger ball provides room for mollification. [`rough_sobolev_matrix`](PDEWeak/RoughPoissonHessian.lean) collects the matrix approximation and the finite-$p$ statements for $u$ and $v_t$. In particular the latter hold on $B_{13/8}$ for each fixed $t$.

* [Real Hessian entry convergence](PDEWeak/RoughMollifierStrong.lean) constructs the [weak complex Hessian](PDEWeak/RoughMatrix.lean). Positivity and the trace bound are stable under convolution.
* [`MatrixApproximation`](PDEWeak/RoughMatrixLp.lean) includes convergence of the matrices and adjugates in every finite $L^p$, and of their determinants in $L^1$. For [Bedford–Taylor identification](PDEWeak/RoughHessianDeterminant.lean), a subsequence becomes decreasing after adding constants tending to zero. The Hessians stay unchanged.
* [`MatrixApproximation.ellipticity`](PDEWeak/RoughMatrixEllipticity.lean) shows $\det U=f$ a.e. and $(m^n/B^{n-1})I\le U\le BI$ when $\operatorname{tr}U\le B$. It also gives the lower and upper bounds for the real cofactor operator.

[`linearization`](PDEWeak/RoughMatrixLinearization.lean) gives the pointwise inequalities simultaneously in the admissible radii,

$$
\mathcal L v_t\ge \frac{ng^n}{t^2}\left(\frac{G_tg}{g}-1\right)
 \ge -\frac{nL}{8(n+1)}g^{n-1}.
$$

The [smooth Piola calculation](PDEWeak/RoughPiola.lean) and the [limit of the fluxes](PDEWeak/RoughFlux.lean) prove divergence freedom of the limiting columns and the weak integration by parts identity. For the [passage with $v_t$](PDEWeak/RoughDifference.lean), $p=2$ suffices. [`uncorrected`](PDEWeak/RoughWeakUncorrected.lean) gives the source term above tested against a nonnegative smooth compactly supported function, then bounds $g$ by $B/n$. In the [main proof](PDEWeak/RoughWeak.lean), adding $L|z-p|^2/[8(n+1)]$ to $v_t$ absorbs that source.

### Weak Harnack inequality

The proof uses the imported homogeneous result `DeGiorgi.weak_harnack_on_ball`. In dimension $d=2n>2$ the parameter $(d-2)/d$ gives exponent one. [Quarter balls](PDEWeak/RoughHarnackQuarter.lean), [overlapping balls](PDEWeak/RoughHarnackChain.lean) and the [quadratic correction](PDEWeak/RoughHarnackSource.lean) yield the required geometry and source term. The resulting [`rough_laplacian_harnack`](PDEWeak/RoughEstimate.lean) gives, for $x\in B_1$, $0<s\le1/8$ and $M_x(r)=\sup_{B_r(x)}v_t$,

$$
\frac{1}{|B_s|}\int_{B_s(x)}\bigl(M_x(2s)-v_t\bigr)
 \le C\bigl(M_x(2s)-M_x(s/2)+s^2\bigr).
$$

The weak Harnack estimate is a conclusion here. It is an input in the separate conditional statements in [Estimates](PDEWeak/Estimates.lean).

### Newton potential and the real Hessian

1. The [cutoff](PDEWeak/RoughNewtonCutoff.lean) is one on $\overline B_{11/8}$ and supported in $\overline B_{23/16}\subset B_{3/2}$. For the [fundamental solution](PDEWeak/RoughNewtonFundamental.lean), the mass of a smooth regularization of the Laplacian fixes the normalization $\Delta_e\Gamma=\delta_0$.
2. [`annularKernelEstimate`](PDEWeak/RoughNewtonAnnulus.lean) subtracts $M_x(2s)$ using annular cancellation, then bounds the integral of $D_{ij}\Gamma(y)v_t(x-y)$ by the Harnack gap and $Cs^2$. On the scales $2^{-k}/8$ the oscillations telescope. The same file gives convergence for arbitrary positive inner cutoffs.
3. For the weak derivative, the [regularized kernel](PDEWeak/RoughNewtonKernelDef.lean) agrees with the original kernel up to the fixed normalization outside the small ball. Its [inner estimate](PDEWeak/RoughNewtonInner.lean) and the [outer estimate](PDEWeak/RoughNewtonOuter.lean) are uniform in the radius. The [weak limit](PDEWeak/RoughNewtonWeak.lean) and [matrix formulation](PDEWeak/RoughNewtonNormalized.lean) give the real Hessian bound for $\Gamma*(\eta v_t)$. This procedure retains the contribution at the pole.
4. [`Represents.green_limit`](PDEWeak/RoughNewtonDistribution.lean) pairs $v_t$ with smooth tests and gives the factor $1/[8(n+1)]$. To test against a singular potential, [`potential_limit_all`](PDEWeak/RoughNewtonTransfer.lean) first makes the $L^1$ kernel error small uniformly in $t$, then passes to the limit at that fixed smoothing radius. The [closure of the weak bound](PDEWeak/RoughNewtonClosure.lean) gives the Hessian estimate for $\Gamma*(\eta\Delta_e u)$.
5. The [remainder](PDEWeak/RoughNewtonDecomposition.lean) is harmonic on $B_{5/4}$. [Interior harmonic estimates](PDEWeak/RoughNewtonHarmonic.lean) control its real Hessian. [Adding the two Hessians](PDEWeak/RoughNewtonSum.lean) proves [`hessian_from_newton`](PDEWeak/RoughNewtonFinish.lean). Mollifying and integrating on segments in the convex ball [bounds the gradient differences](PDEWeak/RoughNewtonGradient.lean). The final step adds the original suprema of $u$ and $Du$.

## Consequences and checks

* [`rough_real_matrix`](PDEWeak/RoughRealMatrix.lean) gives a single symmetric matrix of distributional derivatives in any real orthonormal basis, with an essential bound independent of the basis.
* [`interior_rough_sobolev`](PDEWeak/RoughRegularity.lean) now includes $p=\infty$. [Real and complex entries](PDEWeak/RoughClassicalEntry.lean), [uniqueness](PDEWeak/RoughComplexRegularization.lean) and [`rough_classical_ellipticity`](PDEWeak/RoughPointwise.lean) identify the matrix with the actual second derivative. A countable family of affine charts gives [`interior_c11_with_equation`](PDEWeak/RoughPointwise.lean), including almost everywhere existence and symmetry of the real Hessian and $\det H_{\mathbb C}u=f$ a.e. throughout $B_2$. These are consequences of the estimate.
* The [logarithmic example](PDEWeak/RoughModel.lean) has $n=2$, $r=|z_0|^2$, $q(0)=0$ and $q(r)=(8-\log r)^{-1}$ for $0<r<4$. It uses $u=|z|^2+r q(r)$ and $f=1+q+2q^2+2q^3$. [The initial norm](PDEWeak/RoughModelGradient.lean) works with $\alpha=1/2$ and $U=80$. The [root inequality](PDEWeak/RoughModelLower.lean) has $m=1$, $L=0$ and the mean is at most $3$. [No a.e. representative](PDEWeak/RoughModelApplication.lean) of $f$ or $\sqrt f$ has a positive Hölder exponent near the origin. The [real Hessian](PDEWeak/RoughModelHessian.lean) also fails every such estimate.
* The audit checks the transitive axioms of the local declarations. It traces the proof terms of the main theorem and specified intermediate statements, checks that the unaveraged mixed inequality does not use its averaged consequence, and excludes the final Hessian estimate from the pre-linearization Poisson step. Kernel replay checks the local declarations against the pinned imports. These checks apply to the formal statements. The comparison with the article is a mathematical reading of those statements and their proofs.
