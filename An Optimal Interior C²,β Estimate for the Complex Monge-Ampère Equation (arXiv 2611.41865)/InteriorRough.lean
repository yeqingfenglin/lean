import PDEWeak.HolderPropositions
import PDEWeak.Appendix
import InteriorCMA
import PDEWeak.LiLiZhang
import PDEWeak.LLZFullNorm
import PDEWeak.LLZLocal
import PDEWeak.InteriorSmooth
import PDEWeak.RoughPointwise
import PDEWeak.RoughModel

/-!
# Interior estimates for the complex Monge–Ampère equation

The two main results of arXiv:2611.41865 are
* PDEWeak.interior_c2beta_full_norm for Theorem 1.1,
* PDEWeak.interior_c11_theorem_1_2 for Theorem 1.2.

The second theorem uses equality of the canonical Bedford–Taylor measure
with the integral of the density on Borel sets. The equivalent formulation
PDEWeak.interior_c11_full_norm uses the local weak equation. Theorem
PDEWeak.interior_c11_with_equation also identifies the determinant
of the actual Hessian almost everywhere on the open ball. The example
PDEWeak.RoughModel.logarithmic_example satisfies Theorem 1.2 but has
no positive Hölder exponent for the density or the real Hessian.
-/
