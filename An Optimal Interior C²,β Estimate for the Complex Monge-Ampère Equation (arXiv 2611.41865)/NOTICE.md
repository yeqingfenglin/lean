# Source attribution

[Matrix.lean](InteriorCMA/Matrix.lean) adapts the determinant and spectral comparison proofs in the upstream modules `DirichletDeterminantComparison` and `BedfordTaylorQuadraticDeterminant` of [HongyuChern/KE-ball-symmetry-lean](https://github.com/HongyuChern/KE-ball-symmetry-lean/tree/5f23b1b07ac8da97b5d6bf0ad2c609c007bcb2d8). The proofs have been reorganized for a quantitative trace bound at a contact point. [Viscosity.lean](InteriorCMA/Viscosity.lean) adapts the Hermitian openness argument from `KEBall.DirichletPositiveMatrix` to smooth lower tests. The upstream code is licensed under the [Apache License 2.0](LICENSE-KE-ball.txt).

The [PshLines library](https://github.com/MingchenXia/pshd-lean/tree/0f659d78f788b34592f4df1d951174ecdc3d88e4) supplies the complex Hessian and its coordinate model as a separate Lake dependency.
