# Analytic estimates

The [paper guide](../PaperGuide.md) connects these modules to the full results for weak solutions. Import `InteriorRough` to use all the theorems.

* [Analysis](Analysis.lean) states the Green identities and comparison inputs.
* [TwoScale](TwoScale.lean), [Estimates](Estimates.lean) and [Weighted](Weighted.lean) give the contact and absorption estimates.
* [GreenCommute](GreenCommute.lean) and [GreenTwice](GreenTwice.lean) supply the operators used in the [proof of Appendix A](../PDEWeak/GreenGradient.lean).
* [SharpIteration](../PDEWeak/SharpIteration.lean) gives the geometric gain in Section 3. The older [interpolation argument](Iteration.lean) is an independent estimate with a slower iteration.
* [PshSubmean](PshSubmean.lean) and [Distribution](Distribution.lean) give the distributional bound with factor $8(n+1)$.
* [Annuli](Annuli.lean) proves the cancellation and summation estimates for second derivatives of the Newton potential.
