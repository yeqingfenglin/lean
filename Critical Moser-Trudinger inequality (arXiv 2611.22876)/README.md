# Critical Moser–Trudinger inequality

> [!IMPORTANT]
> **Smoothness is proved by an elliptic argument.** In [Section 3 of the paper](https://arxiv.org/html/2611.22876v2#S3), the proof uses Do’s parabolic smoothing theorem (Theorem 3.1). The Lean proofs of Propositions 3.3 and 3.4 do **not** invoke that theorem. They obtain smoothness up to the boundary directly from the weak mean field equation. The result covers the initial data arising in this paper. General parabolic smoothing for arbitrary admissible initial data is outside the scope of this proof.

This Lean 4 project proves the critical exponential inequality, the exact range of powers and coefficients on each domain admitting a smooth test, and the sharp volume–capacity inequality from [Jie Deng, Xu-jia Wang and Bin Zhou, *Moser–Trudinger inequalities and the complex Monge–Ampère mean field equation*](https://arxiv.org/abs/2611.22876v2). It also treats the actual Monge–Ampère mass in the finite-mass class, the exact mass range of the smooth mean field equation in every positive dimension, and smoothness, classification and uniqueness for finite-energy weak solutions in every positive dimension.

Start with [CriticalMT.lean](CriticalMT.lean) and [DomainLimit.lean](CriticalMT/DomainLimit.lean) for the theorem statements or [Verification.txt](Verification.txt) for the build and axiom audit. The project uses Lean 4.33.1 and a [pinned revision of KE-ball-symmetry-lean](https://github.com/HongyuChern/KE-ball-symmetry-lean/tree/5f23b1b07ac8da97b5d6bf0ad2c609c007bcb2d8). Lake fetches that library and its dependencies. Use `import PaperResults` for the combined development. [PaperResults.lean](PaperAudit/PaperResults.lean) combines elliptic regularity and smooth classification in all positive dimensions. The short `CriticalMT` root file exposes the original estimates. [AuditMT.lean](AuditMT.lean) imports the entire development. See [NOTICE.md](NOTICE.md) for attribution.

## Main theorem

Write $B_R(a)=\{z\in\mathbb C^n: |z-a|<R\}$, $B_R=B_R(0)$ and $H_n=\sum_{j=1}^n 1/j$. Let $n\ge 1$ and let $\Omega\subseteq B_R(a)$ be open. Suppose $u$ is plurisubharmonic in $\Omega$, smooth on an open neighborhood of its closure, vanishes on its boundary and is nonzero somewhere in $\Omega$. Define

$$
\mathcal E(u)=\frac{1}{n+1}\int_\Omega(-u)(i\partial\bar\partial u)^n,\qquad
\|u\|_{\mathcal H_0}=\mathcal E(u)^{1/(n+1)},\qquad
\alpha_n=\frac{2\pi n}{(n+1)^{1/n}}.
$$

Then

$$
\int_\Omega \exp\!\left(\alpha_n
 \left(\frac{-u}{\|u\|_{\mathcal H_0}}\right)^{(n+1)/n}\right)\,dV
 \le |B_R|\,C_n e^{H_n}.
$$

Here $dV$ is Euclidean volume. No symmetry assumption is imposed. The general-domain version for the Cegrell class $\mathcal E_0$ uses the absolute value. The comparison principle ensures that the two expressions coincide on the domain. Lean uses nonnegative extended-real integrals and functions defined on the ambient space, with hypotheses restricted to the indicated sets.

| Lean declaration | Result |
| --- | --- |
| [fullLog](PaperAudit/Rearrange.lean) | Theorem 1.2 with both optimal constants for every finite-energy potential on the ball, including the disc |
| [uniform_iff_of_collar](PaperAudit/DefiningFunction.lean) | Sharpness on a nonempty domain with a smooth defining function that is plurisubharmonic on an inner neighborhood of the boundary |
| [smooth_existence_unique_iff](PaperAudit/RadialFinish.lean) | Theorem 1.5, including smooth uniqueness on the closed disc |
| [BoundedSolution.regular and weak_regular](PDEWeak/WeakRegularity.lean) | Propositions 3.3 and 3.4, including a uniform positive lower metric bound on the closed ball |
| [weak_existence_iff_unconditional](PDEWeak/WeakRegularity.lean) | Exact existence range for finite-energy weak solutions |
| [weak_classification_all, weak_unique_all and bounded_unique_all](PaperAudit/PaperResults.lean) | Explicit weak classification and uniqueness on the open ball for every positive dimension |
| [moser_lemma](PaperAudit/Moser.lean) | Lemma 6.2 for locally absolutely continuous nondecreasing profiles on the negative half-line |
| [critical_smooth_any_center](CriticalMT/Threshold.lean) and [critical_E1_any_center](CriticalMT/Translation.lean) | Theorem 1.1 with the radius of the given enclosing ball, for any center |
| [uniform_iff](CriticalMT/Threshold.lean) | Exact criterion for the class of smooth tests on a fixed domain |
| [domainEnergy_eq_integral](CriticalMT/DomainMeasure.lean) | Integral identification of the energy on arbitrary bounded open sets |
| [log_endpoint](CriticalMT/LogEndpoint.lean) and [log_finite_energy](CriticalMT/LogDomain.lean) | Theorem 1.2 for $n\ge2$ on the ball, and an enclosing-ball estimate on general domains |
| [sharp_log_coefficient](CriticalMT/DiscLog.lean) | Optimal energy coefficient on the unit ball for all $n\ge1$ |
| [volume_capacity_sharp](CriticalMT/CapacitySharp.lean) | Optimal exponent coefficient in Theorem 1.3 |
| [IsF.sublevel](CriticalMT/Hyperconvex.lean) and [sublevel_sharp](CriticalMT/SublevelSharp.lean) | Corollary 1.4 with the mass of the limit, and sharpness tested on the unit ball |
| [MeanField.existence_iff_of_pos](CriticalMT/DiscPohozaev.lean) | Exact range of masses admitting a smooth solution, including dimension one |
| [Weak.uniqueness_of_depth](CriticalMT/WeakUniqueness.lean) | Uniqueness among weak solutions with $-n\le u\le0$ |
| [MeanField.classification](CriticalMT/MeanField.lean) | Smooth Theorem 1.5 for $n\ge2$, and explicit solutions for every $n\ge1$ |
| [Weak.explicit_solution](CriticalMT/WeakEquation.lean) and [Weak.Solution.continuous](CriticalMT/WeakContinuity.lean) | Existence below the critical mass and continuity of the zero extension of every finite-energy solution |
| [critical_moser_trudinger](CriticalMT.lean) | Smooth nonzero potentials with zero boundary data |
| [critical_domain](CriticalMT.lean) | The same estimate for $\mathcal E_0$ on bounded open sets |
| [critical_domain_real](CriticalMT/DomainLimit.lean) | Integrability and the ordinary real-valued integral inequality for $\mathcal E^1$ on bounded open sets |
| [critical_domain_energy](CriticalMT/DomainLimit.lean) | The normalized critical inequality for any nonzero $\mathcal E^1$ potential on a bounded open set |
| [critical_ball](CriticalMT.lean) | The unit energy sublevel of $\mathcal E^1$ on the unit ball |
| [paper_sharp_euclidean](CriticalMT/PowerSharp.lean) | Smooth examples on the unit ball exceeding any proposed bound when the coefficient is larger than $\alpha_n$ |
| [paper_power_sharp](CriticalMT/PowerSharp.lean) | Failure for every power $r>(n+1)/n$ and every positive coefficient |
| [volume_capacity](CriticalMT.lean) | Compact sets in the ball, including the zero-capacity case |
| [sublevel_volume](CriticalMT.lean) | Strict sublevel volumes for decreasing approximations with bounded mass |
| [energy_pos_of_nonzero](CriticalMT/Nonzero.lean) | Strict positivity of the energy of a nonzero potential |
| [critical_of_log](CriticalMT/Ball.lean) | Passage from a logarithmic bound to the critical exponential bound |

KE-ball uses $dd^c_0=i\partial\bar\partial/(2\pi)$, energy $E(u)=\int(-u)(dd_0^c u)^n$ and normalized volume on the ball. Thus $(n+1)\mathcal E=(2\pi)^n E$, and the coefficient for $E(u)\le1$ is $n$. [Normalization](CriticalMT/Normalization.lean), [Dilation](CriticalMT/Dilation.lean) and [Euclidean](CriticalMT/Euclidean.lean) account for the energy, radius and volume conversions. The constant $C_n$ is explicit. No optimality claim is made for this prefactor.

## Proof guide

The proof retains the logarithmic estimate, sublevel sets, obstacle envelopes, contact comparison, energy increments and subextension from the paper. A discrete two-level argument replaces the generalized inverse of the capacity function and the one-dimensional change of variables. The compact-set volume–capacity inequality has an independent proof below.

1. **Logarithmic input.** For $n\ge2$, [LogTest](CriticalMT/LogTest.lean) applies the upstream theorem `KEBallComparator.Targets.criticalInequality` to $(n+1)rw$. Whenever $-w\ge b$ on $S$ and $r>0$,
   $$
   \mu(S)\le \exp\{H_n+r^{n+1}E(w)-(n+1)rb\}.
   $$
2. **Two tests with a common energy tail.** For $E(u)\le1$ and $s>0$, let $T=\int(-u-s)_+(dd_0^c u)^n$. The truncation $p=\max(u,-s)$ satisfies $E(p)\le1-T$. The plurisubharmonic envelope $v$ below $\min(u,2u+s)$ satisfies
   $$
   E(v)-E(u)\le(n+1)\int(u-v)(dd_0^c v)^n \le(n+1)2^n T.
   $$
   Where $-u\ge t>s$, one has $-v\ge 2t-s$. See [Truncation](CriticalMT/Truncation.lean), [Gap](CriticalMT/Gap.lean) and [Energy](CriticalMT/Energy.lean).
3. **Summation at the endpoint.** Set $s_k=(k/n)^{n/(n+1)}$ and $a_k=e^k\mu\{-u\ge s_k\}$. Choose $r$ so that $r^{n+1}=rs_k=k/n$. If $k<l$ and $a_k,a_l>e^{H_n-D}$, the two tests give
   $$
   k\tau\le D,\qquad (l-k)/2\le D+(n+1)2^n\tau l,\qquad \tau=T/n.
   $$
   At most $[8(1+(n+1)2^n)+1]D$ indices exceed this threshold for each positive integer $D$. Summing by threshold gives the uniform integral bound. See [Layers](CriticalMT/Layers.lean), [Counting](CriticalMT/Counting.lean) and [Summation](CriticalMT/Summation.lean).
4. **Complex dimension one.** The [Green kernel superlevel sets](CriticalMT/DiscGreenLevel.lean) have area at most $\pi e^{-t}$. Integrating gives $\mu\{p\le-s\}\le e^{1-s/m}$ for mass at most $m$. For $0<s<b$, a [relative obstacle](CriticalMT/Relative.lean) gives $s m\le E(u)$. Passing to $s\uparrow b$ gives the first test with $H_1=1$. See [Disc](CriticalMT/Disc.lean).
5. **Limits and general domains.** [Extension](CriticalMT/Extension.lean) uses scaling, smooth approximation and Fatou's lemma on the ball. [Domain](CriticalMT/Domain.lean) uses the envelope of the zero extension to subextend an $\mathcal E_0$ potential to the unit ball without increasing its energy.
6. **Sharpness.** [SharpReduction](CriticalMT/SharpReduction.lean) turns a hypothetical supercritical bound into a logarithmic estimate with a smaller energy coefficient. Radial smooth examples contradict this estimate. [PaperSharp](CriticalMT/PaperSharp.lean) restores the paper's normalization. [PowerSharp](CriticalMT/PowerSharp.lean) uses domination at infinity by larger powers. [InteriorSpike](CriticalMT/InteriorSpike.lean) translates and dilates the profiles. [SpikeGluing](CriticalMT/SpikeGluing.lean) inserts each profile into a fixed interior ball using a smooth maximum. It preserves the mass of a fixed boundary potential. [DomainSharp](CriticalMT/DomainSharp.lean) controls the energy outside the interior ball uniformly in the profile parameter.

### Sharpness on an individual domain

Fix an open neighborhood $W$ of $\overline\Omega$. The predicate `TestDomain` requires a nonzero plurisubharmonic test smooth on $W$ and zero on the boundary. Given **one** such test, the bound for the exponential with exponent $A|u/\|u\|_{\mathcal H_0}|^p$ is uniform over the class precisely when

$$
p<\frac{n+1}{n}\quad\text{or}\quad p=\frac{n+1}{n}\ \text{and}\ A\le\alpha_n
$$

for $p,A>0$. This statement isolates the nonemptiness condition. The project does not construct a smooth defining function from an abstract Levi boundary condition.

### The logarithmic inequality

For $n\ge2$, the logarithm of the mean of $e^{-u}$ on the unit ball is at most $\mathcal E(u)/[2\pi(n+1)]^n+H_n$. The code proves the optimality of both constants. For $n=1$ the coefficient $1/(4\pi)$ is optimal. [DiscDeficit](CriticalMT/DiscDeficit.lean) computes the exact deficit $b/(1+b)$ along the bubbles, forcing the additive constant to be at least one. [DiscLog](CriticalMT/DiscLog.lean) proves an upper bound with additive constant $1+\log C_1$. The sharp disc estimate follows from [the half-line bound](PaperAudit/Profile.lean), polarization and [rearrangement](PaperAudit/Rearrange.lean). In particular, `PaperAudit.disc_log` gives the additive constant one. The combined statement [FullLog](PaperAudit/LogReduction.lean) gives both optimal constants in every positive dimension.

## Finite energy on a bounded open set

Import `CriticalMT.DomainLimit` to use the extension to $\mathcal E^1(\Omega)$. The definition of `domainEnergy` takes the supremum of the energies of bounded $\mathcal E_0$ majorants. The supremum agrees with the limit along every decreasing finite-energy approximation. The proof compares a fixed majorant to shifted maxima and uses Bedford–Taylor continuity. On the unit ball this definition agrees with the integral energy in the KE-ball library. For bounded potentials it equals the bounded energy on every bounded open set. [DomainMeasure](CriticalMT/DomainMeasure.lean) constructs the singular measure from strict truncations. It proves convergence against compactly supported continuous tests and against smooth tests with a locally bounded plurisubharmonic weight. The measure ignores the pole set, and the integral of $-u$ against this measure equals the supremum energy. [Translation](CriticalMT/Translation.lean) transfers the estimates without increasing the enclosing radius.

The proof of `critical_domain_energy` uses extended-real values. At a pole the exponential is infinite. The integral estimate implies that the pole set has zero volume. The theorem `critical_domain_real` also gives the ordinary Lebesgue integral and integrability after passing to real values almost everywhere. Nonzero potentials are normalized using the same constants as in the smooth statement.

## Capacity and mass

For compact $K\subset B$, with relative capacity in the $i\partial\bar\partial$ convention and normalized volume $\mu$, the result is

$$
\mu(K)\le \exp\!\left(H_n-2\pi n\,\mathrm{Cap}(K,B)^{-1/n}\right).
$$

Zero capacity gives zero volume directly. [CapacityFinite](CriticalMT/CapacityFinite.lean) defines capacity by testing all plurisubharmonic functions valued in $[-1,0]$ and proves finiteness. [CapacityLimit](CriticalMT/CapacityLimit.lean) imposes the upper obstacle $-1$ only almost everywhere on $K$ with respect to volume. [CapacityObstacle](CriticalMT/CapacityObstacle.lean) proves that the resulting envelope has Monge–Ampère measure supported on $K$. Its mass is therefore bounded by ordinary relative capacity. [Capacity](CriticalMT/Capacity.lean) combines this with the mass estimate.

For $u_j\in\mathcal E_0(\Omega)$ decreasing pointwise to $u$ on $\Omega\subset B_R$, with every total mass bounded by $M>0$, [FiniteMass](CriticalMT/FiniteMass.lean) proves for $s>0$ that

$$
|\{u<-s\}|\le |B_R|\exp\!\left(H_n-\frac{2\pi n s}{M^{1/n}}\right).
$$

For [the class $\mathcal F$](CriticalMT/Hyperconvex.lean) on bounded hyperconvex domains, $M$ may be taken to be the actual total mass of the nonzero limit. The exhaustion is represented by a continuous plurisubharmonic function negative inside and zero outside. [WeightedComparison](CriticalMT/WeightedComparison.lean) and [MassLimit](CriticalMT/MassLimit.lean) compare two approximations. [MassTests](CriticalMT/MassTests.lean) and [MassMeasure](CriticalMT/MassMeasure.lean) identify a unique limit on the compact closure. The exhaustion excludes loss of mass at the boundary. The resulting measure agrees with the finite-energy construction on the intersection. The sharpness arguments for both estimates rule out increasing $2\pi n$ even if the prefactor is allowed to change.

## Mean field equation

[MeanField](CriticalMT/MeanField.lean) uses the smooth positive-definite complex Hessian equation in the real coordinates of KE-ball, with a smooth extension to a neighborhood of the closed ball. For $0<\Lambda<[2\pi(n+1)]^n$ the explicit solution is

$$
u_\Lambda(z)=(n+1)\log\frac{1+b|z|^2}{1+b},\qquad
b=\frac{\Lambda^{1/n}}{2\pi(n+1)-\Lambda^{1/n}}.
$$

The normalized exponential integral of this solution is $1+b$. The code recovers the mass $\Lambda$ in the paper's convention. For $n\ge2$ the upstream smooth classification gives necessity of the mass range and uniqueness on the closed ball. In dimension one, [DiscPohozaev](CriticalMT/DiscPohozaev.lean) computes the first and second moments of the boundary slope. A squared deficit forces $\Lambda<4\pi$. Hence the mass interval for smooth existence is exact in every positive dimension.

[WeakEquation](CriticalMT/WeakEquation.lean) uses $\mathcal E^1(B)$ and the equality of the actual measures

$$
(dd^c_0u)^n=\frac{\Lambda}{(2\pi)^n\int_B e^{-u}\,dV}\,e^{-u}\,dV.
$$

The denominator is positive and finite. [WeakSmooth](CriticalMT/WeakSmooth.lean) converts a smooth solution to this weak equation. [WeakCapacity](CriticalMT/WeakCapacity.lean), [GibbsTail](CriticalMT/GibbsTail.lean) and [Extinction](CriticalMT/Extinction.lean) show that the excess energy vanishes at a finite depth. The pointwise bound includes possible poles. [WeakBarrier](CriticalMT/WeakBarrier.lean) passes comparison with a continuous barrier to the limit using the energy identity. [WeakBoundary](CriticalMT/WeakBoundary.lean) obtains zero boundary limits and membership in $\mathcal E_0$. [WeakStability](CriticalMT/WeakStability.lean) upgrades a small exceptional mass to a pointwise estimate. Applied to the [smooth tests](CriticalMT/WeakApprox.lean), it proves [continuity of the zero extension](CriticalMT/WeakContinuity.lean) for every $n\ge1$.

[WeakRatio](CriticalMT/WeakRatio.lean) orders the partition functions before applying comparison. [WeakUniqueness](CriticalMT/WeakUniqueness.lean) then proves that two solutions of the same mass satisfying $-n\le u,v\le0$ agree throughout the ball. For a subcritical mass, the explicit solution belongs to this class if $(n+1)\log(1+b)\le n$. The restricted classification in this range uses no symmetry or smoothness assumption on the competing weak solution.

### Elliptic regularity and classification

In [Bounded](PDEWeak/Bounded.lean) and [RealRepresentative](PDEWeak/RealRepresentative.lean), bounded real Bedford–Taylor solutions and finite-energy solutions are related on the open ball. Positive mass is part of the solution definitions. Smoothness requires no subcriticality assumption or maximizing property.

* For $n\ge 2$, [smooth initial approximations](PDEWeak/FixedSeeds.lean) and [finite Gibbs inverse iteration](PDEWeak/FiniteDamping.lean) produce pairs of smooth functions converging to the prescribed fixed point with uniform derivative bounds. [Compactness and boundary estimates](PDEWeak/PairRegularity.lean) give $C^2(\overline B)$ and local interior Hölder control of the Hessian.
* For $n=1$, [polynomial Poisson solutions](PDEWeak/DiscComparison.lean) and [boundary estimates](PDEWeak/DiscClosedTwo.lean) give the corresponding bounds on the disc.
* In both cases the [elliptic bootstrap](PDEWeak/DoSliceSmooth.lean) yields smoothness. The explicit flow $V(t,z)=(1-t)v(z)$ then follows from the smooth representative, as proved in [WeakRegularity](PDEWeak/WeakRegularity.lean). Some modules also study conditional parabolic arguments. Those hypotheses are absent from the final regularity and classification theorems.

[PaperResults](PaperAudit/PaperResults.lean) combines this with [smooth classification](PaperAudit/RadialFinish.lean). A finite-energy weak solution exists exactly for $0<\Lambda<[2\pi(n+1)]^n$. It agrees on the open ball with the explicit radial solution. Uniqueness for bounded Bedford–Taylor solutions follows as well.

## Build and verify

Run these commands in this directory.

```sh
lake exe cache get
lake build
lake env lean -j1 AuditMT.lean
lake env lean -j1 --run Replay.lean
```

The first command is optional if the mathlib cache is already present. An initial build also compiles the KE-ball dependencies. [AuditMT.lean](AuditMT.lean) checks transitive dependencies of every declaration in the project library and fails on any axiom outside `propext`, `Classical.choice` and `Quot.sound`.

The audit also traces the local proof dependencies of regularity, existence, classification and uniqueness. It checks for the elliptic estimates and bootstrap and rejects the listed parabolic smoothing hypotheses. [Replay.lean](Replay.lean) rechecks all 201 local library modules in the Lean kernel starting with their external imports.
