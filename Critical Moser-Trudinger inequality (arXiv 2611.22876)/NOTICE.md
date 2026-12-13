# Source attribution

> KE-Ball Symmetry Lean formalization  
> Copyright 2026 The KE-Ball Symmetry Lean formalization contributors.

This project builds on [HongyuChern/KE-ball-symmetry-lean](https://github.com/HongyuChern/KE-ball-symmetry-lean/tree/5f23b1b07ac8da97b5d6bf0ad2c609c007bcb2d8) at commit `5f23b1b07ac8da97b5d6bf0ad2c609c007bcb2d8`. The upstream code is licensed under the [Apache License 2.0](LICENSE-KE-ball.txt).

The local Lean files include adaptations of the upstream Bedford–Taylor mixed product and obstacle arguments, Cegrell approximation and energy estimates, disc Green kernel bounds, radial tests, and changes of variables. New arguments include the two-level endpoint proof and the conversion to the manuscript normalization. The upstream library is fetched separately by Lake.

The general-domain measure construction adapts `KEBall.CegrellTruncatedLimit`, `CegrellMeasure`, `CegrellBoundedEnergy` and `CegrellEnergyConvergence`. Weighted comparison adapts `KEBall.BedfordTaylorEnergyComparison`. The modified modules extend the measure to bounded open sets and allow a separate plurisubharmonic weight. The smooth classification in higher dimension uses the pinned upstream theorem.

The disc Pohozaev proof adapts the upstream `BoundaryConormal`, `BoundaryMass`, `SecondGreen` and `Pohozaev` arguments to complex dimension one. The adjugate there is the identity.

The regularity modules adapt the upstream Dirichlet estimates, Gibbs iteration and estimates for successive iterates to a prescribed weak solution. [TestAlgebra.lean](PDEWeak/TestAlgebra.lean) adapts the positivity argument from `KEBall.DirichletPositiveMatrix`. The local contact and matrix lemmas in the `InteriorCMA` namespace are included here so no other paper project is required.

The paper is [J. Deng, X.-J. Wang, B. Zhou, arXiv:2611.22876v2](https://arxiv.org/abs/2611.22876v2). The Lean development follows the main theorem with a modified proof. It was developed with AI assistance.
