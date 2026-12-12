# Lean proofs in nonlinear analysis and complex geometry

Each directory is an independent Lean 4 project. The guides link the formal statements to the papers and list the analytical or geometric assumptions that remain open.

| Paper | What the code establishes |
| --- | --- |
| [Critical Moser–Trudinger inequality](./Critical%20Moser-Trudinger%20inequality%20%28arXiv%202611.22876%29/) · [arXiv:2611.22876](https://arxiv.org/abs/2611.22876) | Critical inequality on bounded open sets, including finite-energy potentials. Sharp coefficient and power on the ball, volume–capacity comparison and sublevel estimates. |
| [Interior estimates for complex Monge–Ampère](./An%20Optimal%20Interior%20C%C2%B2%2C%CE%B2%20Estimate%20for%20the%20Complex%20Monge-Amp%C3%A8re%20Equation%20%28arXiv%202611.41865%29/) · [arXiv:2611.41865](https://arxiv.org/abs/2611.41865) | Conditional estimates for Green averages, gradient improvement on the unit ball, the distributional Laplacian bound and annular estimates. The final regularity theorems remain open in Lean. |
| [Uniform estimates for the k-Hessian equation](./Uniform%20estimates%20and%20Brezis-Merle%20type%20inequalities%20for%20the%20k-Hessian%20equation%20%28arXiv%202603.25511%29/) · [arXiv:2603.25511](https://arxiv.org/abs/2603.25511) | Conditional capacity, integrability, ABP, energy and concentration results. Two independent smooth examples disprove the closed strong endpoint and the unshifted boundary formulation in v2. |
| [Dimension rigidity on Kähler manifolds](./The%20rigidity%20of%20dimension%20estimate%20for%20holomorphic%20functions%20on%20K%C3%A4hler%20manifolds%20%28arXiv%202510.14371%29/) · [arXiv:2510.14371](https://arxiv.org/abs/2510.14371) | Polynomial growth, dimension counts and covering arguments. The rigidity implications retain explicit geometric hypotheses. |

## Verification

From the selected paper directory, run `lake exe cache get`, then `lake build`. Use `lake env lean AuditMT.lean` in the first project and `lake env lean Audit.lean` in the other three. All projects pin Lean 4.33.1 and include a dependency manifest and a verification record.

These AI-assisted formalizations use the standard axioms of Lean and mathlib. The checks establish the stated Lean propositions under their hypotheses. See the individual guides for differences from the published arguments and for attribution.
