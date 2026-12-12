# Interior regularity

See the [project guide](../README.md) for the correspondence with [arXiv:2611.41865v1](https://arxiv.org/abs/2611.41865v1) and the outstanding PDE inputs.

* [Analysis.lean](Analysis.lean) specifies the Green identities and the comparison assumptions.
* [Interior.lean](Interior.lean) proves the gradient gain and quadratic estimate on the unit ball.
* [PshSubmean.lean](PshSubmean.lean) and [Distribution.lean](Distribution.lean) give the distributional bound with factor $8(n+1)$.
* [Annuli.lean](Annuli.lean) proves the cancellation and summation estimates for second derivatives of the Newtonian potential.
