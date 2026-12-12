# Critical Moser–Trudinger inequality

This Lean 4 project proves the critical exponential inequality, sharpness of its exponent and coefficient on the ball, and the volume–capacity inequality from [Jie Deng, Xu-jia Wang and Bin Zhou, *Moser–Trudinger inequalities and the complex Monge–Ampère mean field equation*](https://arxiv.org/abs/2611.22876v2). It also proves a sublevel volume estimate for decreasing approximations with uniformly bounded mass.

Start with [CriticalMT.lean](CriticalMT.lean) and [DomainLimit.lean](CriticalMT/DomainLimit.lean) for the theorem statements or [Verification.txt](Verification.txt) for the build and axiom audit. The project uses Lean 4.33.1 and a [pinned revision of KE-ball-symmetry-lean](https://github.com/HongyuChern/KE-ball-symmetry-lean/tree/5f23b1b07ac8da97b5d6bf0ad2c609c007bcb2d8). Lake fetches that library and its dependencies. The main file imports the upstream solution. See [NOTICE.md](NOTICE.md) for attribution.

## Main theorem

Write $B_R=\{z\in\mathbb C^n: |z|<R\}$ and $H_n=\sum_{j=1}^n 1/j$. Let $n\ge 1$ and let $\Omega\subseteq B_R$ be open. Suppose $u$ is plurisubharmonic in $\Omega$, smooth on an open neighborhood of its closure, vanishes on its boundary and is nonzero somewhere in $\Omega$. Define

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
6. **Sharpness.** [SharpReduction](CriticalMT/SharpReduction.lean) turns a hypothetical supercritical bound into a logarithmic estimate with a smaller energy coefficient. Radial smooth examples contradict this estimate. [PaperSharp](CriticalMT/PaperSharp.lean) restores the paper's normalization. [PowerSharp](CriticalMT/PowerSharp.lean) uses domination at infinity by larger powers. The examples establish sharpness on the unit ball, hence also for the class of domains considered here. Transferring examples to every fixed domain, the flow arguments, the mean field equation and the extremizer problem are outside this formalization.

## Finite energy on a bounded open set

Import `CriticalMT.DomainLimit` to use the extension to $\mathcal E^1(\Omega)$. The definition of `domainEnergy` takes the supremum of the energies of bounded $\mathcal E_0$ majorants. The supremum agrees with the limit along every decreasing finite-energy approximation. The proof compares a fixed majorant to shifted maxima and uses Bedford–Taylor continuity. On the unit ball this definition agrees with the integral energy in the KE-ball library. For bounded potentials it equals the bounded energy on every bounded open set. For singular potentials on general domains, identifying the energy with an integral against a singular Monge–Ampère measure remains a separate problem.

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

The bound $M$ is imposed on the approximating sequence. Identifying the best such bound with the Monge–Ampère mass of a general limit in $\mathcal F$ is a separate step.

## Build and verify

Run these commands in this directory.

```sh
lake exe cache get
lake build +CriticalMT.DomainLimit
lake env lean AuditMT.lean
```

The first command is optional if the mathlib cache is already present. An initial build also compiles the KE-ball dependencies. [AuditMT.lean](AuditMT.lean) checks transitive dependencies of every declaration in the project library and fails on any axiom outside `propext`, `Classical.choice` and `Quot.sound`.
