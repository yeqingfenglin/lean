# An optimal interior $C^{2,\beta}$ estimate for the complex Monge–Ampère equation

[All eleven results and proof comparison](PaperGuide.md) · [Theorem 1.1 and Corollary 1.1](Theorem11.lean) · [Theorem 1.2](Theorem12.lean) · [Verification](Verification.txt)

This project formalizes all numbered statements of [Deng, Hu, Huang, Liu, Sheng and Zhang, arXiv:2611.41865v1](https://arxiv.org/abs/2611.41865v1). The [proof comparison](PaperGuide.md) gives the exact entry points and identifies changes in the arguments, especially in Appendix A and the final smoothness step.

## Hölder and smooth densities

For $n\ge2$, $1-2/n<\alpha\le1$ and $0<\beta<1$, a $C^{1,\alpha}$ plurisubharmonic Bedford–Taylor solution on $B_2$ with $f\in C^\beta$ and $\inf f>0$ satisfies a full interior $C^{2,\beta}$ estimate on $B_1$. The constant depends only on the dimension, exponents, input norms and positive lower bound. [Theorem 1.1](PDEWeak/LLZFullNorm.lean) uses the two-scale contact argument, the exact geometric improvement of the gradient exponent and a [proof of the cited Li–Li–Zhang theorem](ProofGuide.md). [Corollary 1.1](PDEWeak/InteriorSmooth.lean) gives smoothness on any open set for smooth positive density.

```lean
import InteriorRough

#check PDEWeak.interior_c2beta_full_norm
#check PDEWeak.interior_smooth
#check PDEWeak.proposition_3_1
#check PDEWeak.proposition_3_2
#check PDEWeak.lemma_A_1_sup
```

## The rough-density estimate

Let $B_r=B_r(o)\subset\mathbb C^n$ with $n\ge2$ and $1-2/n<\alpha\le1$. Suppose $u\in C^{1,\alpha}(B_2)$ is plurisubharmonic and $\det(u_{i\bar j})=f$ in the Bedford–Taylor sense, with $f\in L^1(B_2)$. For $g=f^{1/n}$ assume

$$
g\ge m>0\quad\text{a.e.},\qquad \Delta_e g\ge-L\quad\text{in distributions}.
$$

If $\lVert u\rVert_{C^{1,\alpha}(B_2)}\le U$ and the mean of $g$ is at most $M$, then

$$
\lVert u\rVert_{C^{1,1}(B_1)}\le C(n,\alpha,U,m,L,M).
$$

The norm includes $u$, $Du$ and the Lipschitz seminorm of $Du$. The potential and density have no prescribed exterior values. The canonical measure uses the factor $n!/\pi^n$ for the coordinate determinant. The equivalence between the signed measure equation and the local Bedford–Taylor formulation is proved in [RoughTheorem](PDEWeak/RoughTheorem.lean).

### Using the results

```lean
import InteriorRough

#check PDEWeak.interior_c11_theorem_1_2
#check PDEWeak.interior_c11_full_norm
#check PDEWeak.interior_c11_with_equation
#print axioms PDEWeak.interior_c11_theorem_1_2
```

| Result in namespace `PDEWeak` | What it provides |
| --- | --- |
| [`interior_c11_theorem_1_2`](PDEWeak/RoughTheorem.lean) | Canonical measure statement from the paper with a constant uniform in $o,u,f$. |
| [`interior_c11_full_norm`](PDEWeak/RoughFullNorm.lean) | Equivalent version accepting `BTSolution`. |
| [`BTSolution.mixed_distribution`](PDEWeak/RoughMixedDistribution.lean) | The distributional mixed trace inequality needed for quadratic tests. |
| [`RoughContact.proposition_4_1` and `proposition_4_2`](PDEWeak/RoughContactPropositions.lean) | Fixed second averaging radius and rescaling with the power in the paper. |
| [`RoughContact.proposition_4_3`](PDEWeak/RoughContactLaplacian.lean) | Quadratic averaging error and distributional Laplacian bound. |
| [`BTSolution.rough_interior_W2p`](PDEWeak/RoughPoissonLocal.lean) | Local Sobolev regularity before weak linearization. |
| [`rough_laplacian_harnack`](PDEWeak/RoughEstimate.lean) | The weak Harnack inequality of exponent one for the normalized error. |
| [`RoughNewton.annularKernelEstimate`](PDEWeak/RoughNewtonAnnulus.lean) | Cancellation and the bound by a difference of suprema plus the squared radius. |
| [`rough_real_matrix`](PDEWeak/RoughRealMatrix.lean) | An essentially bounded symmetric weak real Hessian in any orthonormal basis. |
| [`interior_c11_with_equation`](PDEWeak/RoughPointwise.lean) | The same norm bound, a Lipschitz estimate, and the classical equation a.e. throughout the open ball. |
| [`RoughModel.logarithmic_example`](PDEWeak/RoughModel.lean) | A checked example where no positive Hölder exponent works for the density, its root or the Hessian near zero. |

The [rough-density guide](RoughGuide.md) traces the proof in the order of Section 4, including the additional arguments used to establish the cited analytic inputs in the required cases. The separate [Hölder guide](ProofGuide.md) explains the alternative proof of the cited Li–Li–Zhang estimate. See [LiLiZhang](PDEWeak/LiLiZhang.lean), [the full Hölder-norm statements](PDEWeak/LLZFullNorm.lean), [local regularity](PDEWeak/LLZLocal.lean) and [the smooth-density corollary](PDEWeak/InteriorSmooth.lean).

## Reproducing the verification

Use Lean 4.33.1 and the public Git revisions in [lake-manifest.json](lake-manifest.json). The project is self-contained apart from those dependencies. On a fresh installation, `lake exe cache get` can fetch mathlib's cached artifacts. With PowerShell 7, run `./Verify.ps1` from this directory. The [script](Verify.ps1) uses a single Lean worker, checks the declaration counts and recorded axioms, and writes [Verification.txt](Verification.txt) after all checks pass.

The individual commands also work without PowerShell.

```sh
lake build
lake env lean -j1 Audit.lean
lake env lean -j1 --run Replay.lean
lake env lean -j1 Theorem11.lean
lake env lean -j1 Theorem12.lean
lake env lean -j1 Example.lean
lake env lean -j1 BoundaryExample.lean
```

* [Audit](Audit.lean) covers all 311 library modules, including private lemmas. It rejects local axioms, unsafe and partial declarations. It allows only `propext`, `Classical.choice` and `Quot.sound` in transitive axiom lists. The proof dependency checks distinguish the rough and Hölder arguments.
* [Replay](Replay.lean) starts with the external imports alone and uses Lean's kernel to replay the distinct project declarations. Independently generated equation and congruence lemmas are accepted only for listed names and only after checking equality of statements, proof terms, universe parameters and declaration lists.
* [Theorem11](Theorem11.lean) and [Theorem12](Theorem12.lean) expand the paper hypotheses and derive the three main results from the library. [Example](Example.lean) and [BoundaryExample](BoundaryExample.lean) check the quadratic and boundary examples for the Hölder case. These application files are checked separately from the libraries.
* The audit and replay establish the Lean declarations relative to their imported libraries. The [proof comparison](PaperGuide.md) documents the mathematical correspondence with the paper.

See [NOTICE.md](NOTICE.md) and the [upstream license](LICENSE-KE-ball.txt) for attributions.
