# From a weak determinant equation to a Hölder bound on the real Hessian

[Li, Li and Zhang, Theorem 1.2](https://arxiv.org/pdf/1705.08634#page=2) is the final regularity input cited in [Deng et al., Theorem 1.1](https://arxiv.org/html/2611.41865v1#S1). This guide explains the alternative proof in Lean. Its main simplification is that the smooth complex Monge–Ampère problem used for comparison has **constant boundary data**. All the dependence on the original potential is placed in a smooth positive density away from the centre of the model ball.

## Reading the statements

Write $H_u=(u_{i\bar j})$ and let $D$ denote the real Fréchet derivative. Throughout this guide, $\beta$ is the density exponent, $\eta$ is the gradient exponent in Li–Li–Zhang and $\alpha$ is the initial gradient exponent in Deng et al. The two declarations named `li_li_zhang_theorem_1_2` and `li_li_zhang_full_norm` revert to the letters in Li–Li–Zhang.

| Result | Hypotheses on the dimension and exponents | Lean declaration in `PDEWeak` |
| --- | --- | --- |
| Li–Li–Zhang, Theorem 1.2 | $n\ge1$, $0<\beta<1$, $1-\beta/[n(2+\beta)-1]<\eta<1$ | [`li_li_zhang_full_norm`](PDEWeak/LLZFullNorm.lean) |
| Local form | Same exponents, only local Hölder bounds and pointwise positivity | [`li_li_zhang_local`](PDEWeak/LLZLocal.lean) |
| Deng et al., Theorem 1.1 | $n\ge2$, $0<\beta<1$, $1-2/n<\alpha\le1$ | [`interior_c2beta_full_norm`](PDEWeak/LLZFullNorm.lean) |
| Deng et al., Corollary 1.1 | $n\ge2$, $1-2/n<\alpha\le1$, smooth $f>0$ | [`interior_smooth`](PDEWeak/InteriorSmooth.lean) |

The [weak equation](PDEWeak/BedfordTaylor.lean) is the local Bedford–Taylor relation for the measure $(n!/\pi^n)f\,dV$ in the PshLines convention. The relation includes local boundedness and plurisubharmonicity. It quantifies over decreasing smooth approximations on relatively compact open sets. The smooth case `BTSolution.of_smooth` checks that the coordinate equation is exactly $\det H_u=f$. [`local_measure_iff_top_measure`](PDEWeak/LLZFullNorm.lean) proves that this relation is equivalent to equality with the canonical top measure for a locally bounded PSH function. The version `li_li_zhang_top_measure` derives local boundedness from continuity and starts directly from that equality. Neither a global mass bound nor a continuous extension across the boundary occurs in the final statements.

The [norms](PDEWeak/LLZNorm.lean) are sums of separate suprema and the Hölder seminorm of the highest real derivative. They take values in the extended nonnegative reals so unbounded data cannot be accidentally assigned a finite norm. Mathlib's `eHolderNorm` is applied to the restriction to the specified set. For example,

$$
\|u\|_{2,\beta;s}=\sup_s|u|+\sup_s\|Du\|+\sup_s\|D^2u\|+[D^2u]_{\beta;s}.
$$

`C2BetaBound` bounds the pointwise sum by $C$ and the last seminorm by $C$. The theorem `C2BetaBound.full_norm` converts this to the displayed norm with bound $4C$.

The constant for the domain theorem is chosen before the open domain $\Omega$, the subset $s$, the potential and the density. It depends on the dimension, exponents, an upper bound for each input norm, the positive density floor and a positive margin $\delta$ with $B_\delta(p)\subset\Omega$ for all $p\in s$. For a relatively compact subset, [`li_li_zhang_on_compact`](PDEWeak/LLZFullNorm.lean) derives a margin by compactness and gives the same estimate. No uniform Hölder bound up to the boundary is asserted.

[`ball_margin_iff_frontier_distance`](PDEWeak/LLZFullNorm.lean) proves that the ball condition is equivalent to $s\subset\Omega$ and $\delta\le\inf_{p\in s}\inf_{q\in\partial\Omega}|p-q|$. An empty infimum has value $+\infty$. The statement `li_li_zhang_boundary_distance` uses this distance and the canonical measure equation directly.

## 1. First-order improvement without a second-order estimate

The upper and lower tests are obtained from Bedford–Taylor comparison. Upper contacts give the mixed trace inequality. To pass it through the Green average $\mathcal G_t$, pull back by a linear change of variables reducing the mixed trace to the ordinary Laplacian. Compare with harmonic approximations on spheres, then integrate the resulting inequalities. The [mixed inequality](PDEWeak/MixedContinuous.lean) and [determinant bound](PDEWeak/GreenDeterminant.lean) give

$$
H_{\mathcal G_tu}\ge0,\qquad
\det H_{\mathcal G_tu}\ge\bigl(\mathcal G_t(f^{1/n})\bigr)^n .
$$

The two-scale argument and [iteration](PDEWeak/SharpIteration.lean) of Deng et al. now apply. With density exponent $b$ the gradient loss after $j$ steps is $(1-b/2)^j\delta_0$. The proof of [Theorem 1.1](PaperGuide.md) takes $b=\beta$. The auxiliary step in the proof of the cited theorem below also allows a smaller exponent. To reach any fixed $\gamma<1$, take $b=\min(\beta,1-\gamma)$ and use [`holder_arbitrary_from_BT`](PDEWeak/Estimates.lean). Its proof uses the Green estimates alone. In particular, the input to [`llz_gradient`](PDEWeak/LLZScale.lean) is independent of the final Li–Li–Zhang estimate. For $n\ge2$ the high-exponent hypothesis implies the lower threshold $1-2/n$.

On $B_{3/2}$ fix $\gamma=1-\sigma$. The new gradient bound holds on $B_{5/4}$. The choice of $\sigma$ depends on the degree $N$ of the Calabi bound in Section 4. The [choice in Lean](PDEWeak/LLZAssemblyPowers.lean) is

$$
\sigma=\frac{\beta}{64(1+3n+3n^3N)},\qquad
3n\sigma\le\frac{\beta}{2},\qquad 3n^3N\sigma\le\frac{\beta}{64}.
$$

The proof uses one fixed exponent, so it needs no uniformity in $\gamma$ as $\gamma$ increases to one.

## 2. A smooth comparison problem with constant boundary values

For $p\in B_{9/8}$ and small $r>0$ work on the chart

$$
u_r(x)=r^{-2}u(p+rx),\qquad f_r(x)=f(p+rx),\qquad b=f(p).
$$

[`BTSolution.zoom`](PDEWeak/LLZScaleBT.lean) checks the transformation of the actual weak measure. The gradient seminorm of $u_r$ has loss $r^{-\sigma}$ and the oscillation of the density root is $O(r^\beta)$. All constants below are chosen uniformly in the chart, the scale and the solution.

1. [Prepare a comparison function](PDEWeak/LLZPrepare.lean). Use two Green averages at radii $r^2$ and $r^3$ in the chart, followed by a quadratic correction. The resulting $w$ has $H_w>0$, $\det H_w\ge b$, $|w-u_r|\le e$ and $\operatorname{tr}H_w\le D r^{-3\sigma}$ on the closed unit ball, where $e=D r^\beta$. The proof also gives a $C^{2,1}$ bound of order $r^{-10}$. The second average supplies the Lipschitz control of the Hessian.
2. [Make the boundary value constant](PDEWeak/LLZReference.lean). A smooth convex positive-part correction produces $z=w$ on $\overline B_{3/4}$ and $z=c$ on $\partial B_1$, preserving the determinant floor. The function $d=\det H_z$ has size and Lipschitz constant bounded by a polynomial in $r^{-1}$.
3. [Modify the density](PDEWeak/LLZLocalizationCutoff.lean). Put $g=b+\chi(d-b)$ with $\chi(x)=\max(0,\min(1,8|x|-3))$. Thus $g=b$ on $\overline B_{3/8}$ and $g=d$ outside $B_{1/2}$. The [one-sided smoothing](PDEWeak/LLZSolveDensity.lean) retains the central constant on $B_{1/4}$. The smoothed density $\tilde g$ satisfies $b\le\tilde g\le g+e^n/2$ and $\tilde g\ge d$ outside $B_{1/2}$.
4. [Solve the smooth problem](PDEWeak/LLZSolveBounds.lean). Apply `KEBall.exists_smoothNear_dirichlet_prescribed_density` with zero boundary value, then add $c$. The smooth model $v$ has $\det H_v=b$ on $B_{1/4}$. The first two log-density derivative bounds give an initial real Hessian estimate $O(r^{-P})$ for a fixed $P$.
5. [Compare by barriers](PDEWeak/LLZBarrier.lean). The one-sided inequalities on the annulus force the relevant maxima either onto the boundary or into the region where $z=w$ and $|w-u_r|\le e$. The quadratic barriers give $|v-u_r|\le17e$ on $\overline B_{3/4}$.

Only the smaller ball enters the subsequent regularity argument. This is why a general solvability theorem with nonconstant Green boundary data is unnecessary.

## 3. Removing the initial polynomial loss

Let $G=H_v$, $A=G^{-1}$, $T=\operatorname{tr}G$ and $\mathcal L h=\operatorname{tr}(A H_h)$. Inside $B_{1/4}$ the determinant is constant. Differentiating the log determinant gives $\mathcal L T\ge0$. If the reference Hessian satisfies $H_w\ge\kappa I$ and $|v-w|\le\varepsilon$, take a closed ball of radius $d$ centred at $q$ in this region, and let $U$ bound $T$ there. Maximize

$$
T(x)+\frac{4U}{\kappa d^2}\bigl(w(x)-v(x)\bigr)
-\frac{2U}{d^2}|x-q|^2 .
$$

At a boundary maximum the quadratic penalty already controls $T(q)$. At an interior maximum the linearized equation gives $\operatorname{tr}A\le 2n/\kappa$. If $b\le M$, the [local trace inequality](PDEWeak/LLZTraceMaximum.lean) is

$$
T(q)\le nM\max(1,2n/\kappa)^n+\frac{8\varepsilon}{\kappa d^2}U .
$$

By the determinant lower bound $m$ and the trace estimate in Section 2, one may use $\kappa=m/(D r^{-3\sigma})^n$ after enlarging the fixed coefficient $D$. The factor multiplying $U$ is $O(r^{\beta/2})$ for fixed $d$, since $\varepsilon=O(r^\beta)$ and $3n\sigma\le\beta/2$. [Finitely many concentric restrictions](PDEWeak/LLZTraceIteration.lean) absorb the initial $r^{-P}$ term. The number of restrictions and $d$ can be fixed before choosing $r$. The resulting [two trace bounds](PDEWeak/LLZTrace.lean) are

$$
T,\ \operatorname{tr}A \ \le C r^{-3n^3\sigma}
\qquad\text{on }\overline B_{1/8}.
$$

## 4. A polynomial estimate for the real Laplacian

The proof only needs the size of $\Delta v(0)$ and the oscillation of $\Delta v$ from the centre. It proves the needed Calabi computation in coordinates. Put $\Gamma_i=(\partial_iG)A$ and $R_{i\bar j}=\partial_{\bar j}\Gamma_i$. Constant determinant and Kähler symmetry give the vanishing contraction of $R$. The [connection identities](PDEWeak/LLZConnection.lean) and [contractions](PDEWeak/LLZContract.lean) make both contracted orders of the covariant second derivative of $\Gamma$ vanish. Metric compatibility gives the [Bochner formula](PDEWeak/LLZBochner.lean) for $S=|\Gamma|_G^2$,

$$
\mathcal L S=|\nabla\Gamma|_G^2+|\bar\partial\Gamma|_G^2.
$$

The trace energy $Q=\mathcal L T$ obeys $S\le(\operatorname{tr}A)Q$ and $Q\le TS$. With $\psi=1/64-|x|^2$, [completing two squares](PDEWeak/LLZCutoff.lean) gives $\mathcal L(\psi^2 S)\ge-8(\operatorname{tr}A)S$. Suppose the two traces are bounded by $M\ge1$ on $\overline B_{1/8}$. At a maximum of $\psi^2S+9M^2 T$ there, one has $\psi^2 S=0$, by the vanishing of the weight at the boundary or the maximum principle inside. Since $\psi\ge1/100$ on $\overline B_{1/16}$, [`Calabi.local_energy`](PDEWeak/LLZLocalEnergy.lean) gives

$$
S\le90000 M^3,\qquad Q\le90000 M^4.
$$

The [trace gradient bound](PDEWeak/LLZGradientEnergy.lean) and $\Delta v=4T$ give, on $\overline B_{1/16}$,

$$
|\Delta v(x)-\Delta v(0)|\le C M^3 |x|,\qquad
|\Delta v(0)|\le C M^3 .
$$

This proves [`llz_calabi`](PDEWeak/LiLiZhang.lean) with degree $N=3$. The [assembly](PDEWeak/LLZAssembly.lean) substitutes the trace bounds from Section 3. The power loss is at most $\beta/64$. Subtracting the first-order Taylor polynomial of $u_r$ gives the same loss for the size of $v$ modulo an affine function.

## 5. The first real Hessian estimate

The [Poisson argument](PDEWeak/LLZInitialPoisson.lean) subtracts the affine part and a quadratic accounting for the central Laplacian. Harmonic replacements on dyadic balls produce a quadratic approximation of $v$ with error $O(r^{-\beta/64} t^{2+1/2})$ at relative radius $t$. Set $t=r^{\beta/4}$ and return to the physical radius $s=rt$. The [two errors](PDEWeak/LLZInitialScale.lean) satisfy

$$
r^2\bigl(r^\beta + r^{-\beta/64}t^{2+1/2}\bigr)
=r^{2+\beta}+r^{2+39\beta/64}
\le 2s^{2+\beta/16}
\qquad(0<r\le1).
$$

Every sufficiently small $s$ occurs. The [Campanato argument](PDEWeak/LLZCampanato.lean) compares the jets of successive polynomials and identifies their limits with the actual first and second Fréchet derivatives. This proves [`llz_initial`](PDEWeak/LLZInitial.lean) with exponent $\beta/16$ on $B_{9/8}$.

## 6. The full exponent and applications

At a $C^2$ point the solution [tests itself from both sides](PDEWeak/ClassicalEquation.lean), so the determinant identity holds pointwise. Positivity and the real Hessian bound keep the complex Hessian in a uniformly elliptic range. Freeze the derivative of the determinant at the centre, use [uniformly controlled linear coordinates](PDEWeak/LLZEndpointCoordinates.lean) to reduce it to the Laplacian, and bound the [quadratic Taylor remainder](PDEWeak/LLZEndpointDeterminant.lean). If $D^2u$ is $\gamma$-Hölder, then after subtracting the central quadratic the transformed source is $O(|x|^\beta+|x|^{2\gamma})$. The [one-step estimate](PDEWeak/LLZEndpointStep.lean) gives any exponent $0<a\le\min(2\gamma,\beta)$. [Finite iteration](PDEWeak/LLZEndpoint.lean) on nested balls reaches exactly $\beta$ on $B_1$.

In [complex dimension one](PDEWeak/LLZApplicationDisc.lean) the determinant is $\Delta u/4$. Subtract the quadratic for the frozen value and use harmonic replacement directly. The disc argument for the Hessian seminorm requires only continuity and a bound on the potential in addition to the density data. It bypasses Sections 1–4.

[Domain localization](PDEWeak/LLZDomain.lean) uses a normalized chart of scale $\delta/2$ around each point of the subset. The normalization leaves the real Hessian unchanged. Nearby pairs lie in one chart and separated pairs are controlled by the supremum of the Hessian. This also works on disconnected open sets.

For the [lower gradient threshold](PDEWeak/LiLiZhang.lean), the independent first-order iteration first produces one exponent in the open Li–Li–Zhang interval. The bound for the real Hessian then follows from the theorem just proved. The case $\alpha=1$ for the initial gradient is included.

For [smooth positive density](PDEWeak/InteriorSmooth.lean), choose a small ball where the density stays positive and use local Lipschitz continuity to take $\beta=1/2$. The two-point Hölder estimate in real coordinates and the classical determinant equation meet the hypotheses of `KEBall.contDiffAt_infty_of_positive_determinant_smooth_density`. The coordinate isometry transports the resulting smoothness back to the original solution.

## Scope

The high-exponent estimate is proved here via the independent Green iteration, a constant-boundary comparison problem and the local Calabi and Poisson estimates. This is an alternative argument for the cited result. No claim is made that it reproduces every intermediate theorem in Li–Li–Zhang. The [rough-density proof](RoughGuide.md) establishes Theorem 1.2 of arXiv:2611.41865 separately, including the required weak Harnack bound.
