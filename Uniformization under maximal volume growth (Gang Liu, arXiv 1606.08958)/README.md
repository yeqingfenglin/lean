# Uniformization under maximal volume growth

**Gang Liu's Theorem 1.1 remains open in this Lean project.** [Main.lean](LiuUniformization/Main.lean) defines the target `LiuTheorem11`. The proved theorem `theorem_1_1_of_radial_limit` constructs a chart from the geometric hypotheses **plus** a polynomial-growth affine embedding and radial limit data.

The reference is [Gang Liu, *On Yau's uniformization conjecture*, Theorem 1.1 and Section 6](https://arxiv.org/pdf/1606.08958v2). The goal is a biholomorphism with $\mathbb C^n$ whose forward coordinates have polynomial growth. [`PolynomialChart`](LiuUniformization/Diagonal.lean) records the equivalence, holomorphicity of both directions and a common natural growth bound on those coordinates.

## What remains unfinished

1. **Construct the affine embedding.** Starting from the geometric assumptions, find finitely many polynomial-growth holomorphic functions defining an [`AffineEmbedding`](LiuUniformization/Affine.lean). It requires a topological embedding, injective differential everywhere and algebraic image. This is the input associated with [Liu's affine algebraic variety theorem](https://annals.math.princeton.edu/2016/184-3/p04). The ambient dimension may exceed $n$.
2. **Obtain the limiting basis.** For the span $V$ of these coordinates and constants, construct bases $b_k$ containing the constant one, sample maps $q_k:Y\to X$ and linearly independent functions $v_i$ with $b_{k,i}(q_k(y))\to v_i(y)$. The initial basis fixes the degrees $d_i$.
3. **Construct the radial action.** Produce endomorphisms $L_k$ of $V$ that eventually agree at each fixed point with differentiation along a tangent vector. Prove $(L_k b_{k,i})(q_k(y))\to-2d_i v_i(y)$ on the nonconstant vectors. Compactness, extension at zeros and the radial span assertion in Claim 6.2 still need geometric proofs.

The [finite test](LiuUniformization/Sample.lean) gives another sufficient condition. Once the embedding and growth bound are supplied, it suffices to find a single endomorphism passing the tangency test whose nonconstant block satisfies [`strictlyStableRows`](LiuUniformization/Spectral.lean) in a basis containing 1. This requires every Gershgorin row disc to lie in the open left half-plane. Constructing such an operator from geometry also remains open.

## Geometric conventions and relation to rigidity

The source is connected and has a smooth Riemannian metric, its Levi-Civita connection, a parallel orthogonal complex structure and a compatible complex atlas. Its real dimension is $m+1=2n$. The distance agrees with the intrinsic distance and volume is the Borel volume for the same metric. The target assumes completeness, nonnegative holomorphic bisectional curvature and a lower bound $c r^{2n}$ on all balls centered at one point for some $c>0$. Noncompactness follows. [Volume.lean](LiuUniformization/Volume.lean) also proves equivalence with a positive limit of the volume ratio at a specified center.

The [rigidity project](../The%20rigidity%20of%20dimension%20estimate%20for%20holomorphic%20functions%20on%20K%C3%A4hler%20manifolds%20%28arXiv%202510.14371%29/) supplies the shared geometry, three-circle theorem and gradient estimates. Its Lake package name is `kahlerEstimates`. This folder contains the 26 modules of `LiuUniformization` and refers to the sibling directory by relative path. The imports under `KahlerRigidity.CheegerColding` come from that paper's application modules. The [general Cheeger–Colding project](../Cheeger-Colding%20theory/) builds separately.

* [Theorem 1.8 of Chu–Deng–Hao–Li](../The%20rigidity%20of%20dimension%20estimate%20for%20holomorphic%20functions%20on%20K%C3%A4hler%20manifolds%20%28arXiv%202510.14371%29/KahlerRigidity/CheegerColding/DimensionRigidity.lean) deduces maximal volume growth from $\dim_{\mathbb C} O_d(X)\ge \binom{n-1+d}{d}+1$. The desired direction here goes from volume growth to global coordinates.
* [The linear case](../The%20rigidity%20of%20dimension%20estimate%20for%20holomorphic%20functions%20on%20K%C3%A4hler%20manifolds%20%28arXiv%202510.14371%29/KahlerRigidity/CheegerColding/LinearUniformization.lean) gives `polynomial_chart_linear` in [Main.lean](LiuUniformization/Main.lean) under $\dim_{\mathbb C}O_1(X)\ge n+1$. For general $d$, `theorem_1_9_of_liu` consumes `LiuTheorem11` as an explicit argument.

## What is proved

| Part | Lean entries | Conclusion |
| --- | --- | --- |
| Volume and degrees | [Volume](LiuUniformization/Volume.lean), [Degree](LiuUniformization/Degree.lean), [Main](LiuUniformization/Main.lean) | A common positive asymptotic volume ratio, invariance under sublinear shifts, and degree at least one for each nonconstant polynomial-growth holomorphic function. |
| Growth filtration | [Doubling](LiuUniformization/Doubling.lean), [Order](LiuUniformization/Order.lean), [Filtration](LiuUniformization/Filtration.lean) | Finitely many degrees in a finite-dimensional growth space, complements of lower levels and uniform lower growth ratios on each complementary space. |
| Division | [Product](LiuUniformization/Product.lean), [Division](LiuUniformization/Division.lean) | Real growth degrees add for products of nonzero polynomial-growth holomorphic functions. For a holomorphic quotient with nonzero polynomial-growth denominator, `quotient_degree` cancels the exact degree of the denominator in Liu's Lemma 6.1. |
| Limits in Claim 6.2 | [LimitGrowth](LiuUniformization/LimitGrowth.lean) | `exponent_of_local_doubling` controls the degree of a holomorphic limit from doubling on expanding balls. `exponent_of_leibniz_limit` passes the product rule to pointwise limits and applies degree cancellation. |
| Radial action | [CoefficientLimit](LiuUniformization/CoefficientLimit.lean), [RadialLimit](LiuUniformization/RadialLimit.lean), [Spectral](LiuUniformization/Spectral.lean) | Pointwise convergence of the moving basis and its radial action to independent functions and their prescribed multiples gives (6.2). Negative real parts of the limiting weights imply eventual strict row stability. |
| Tangency | [Tangency](LiuUniformization/Tangency.lean), [Sample](LiuUniformization/Sample.lean), [VectorField](LiuUniformization/VectorField.lean) | A fixed set of at most $(\dim V)^2$ points tests every endomorphism of $V$. Exact tangency yields a derivation on holomorphic functions. |
| Affine contraction | [Affine](LiuUniformization/Affine.lean), [Action](LiuUniformization/Action.lean), [Contraction](LiuUniformization/Contraction.lean), [Weights](LiuUniformization/Weights.lean), [Semisimple](LiuUniformization/Semisimple.lean), [AdaptedBasis](LiuUniformization/AdaptedBasis.lean), [Stable](LiuUniformization/Stable.lean) | A change of generators preserving the span with constants preserves the affine embedding. If the generalized zero eigenspace consists of constants and the other eigenvalues have negative real parts, the derivation gives a diagonal contraction preserving the image in both directions. |
| Global coordinates | [Projection](LiuUniformization/Projection.lean), [Retraction](LiuUniformization/Retraction.lean), [Diagonal](LiuUniformization/Diagonal.lean) | For a closed polynomial-growth holomorphic embedding with injective differential whose image is invariant under a diagonal contraction and its inverse, a nonsingular coordinate minor at the attracting point yields a global chart. |

The division proof uses $M_f(R)M_g(R)\le C M_{fg}(2R)$, where $M$ is the maximum modulus on a closed ball. The bound is uniform for $g$ in a fixed polynomial growth class. It follows from a weighted interior maximum for $f$, the gradient estimate, and the three-circle theorem for $g$. The proof uses the bisectional-curvature assumptions of this project. The more general Ricci-curvature version of Mok's result is outside its scope.

The final contraction argument works directly in the algebra of holomorphic functions. Generalized weights add under multiplication. Splitting a vanishing polynomial into its weight components proves invariance under exponential rescaling. This gives a proof independent of the analytic normal form of a holomorphic flow.

## Verification

Keep this directory next to the [rigidity directory](../The%20rigidity%20of%20dimension%20estimate%20for%20holomorphic%20functions%20on%20K%C3%A4hler%20manifolds%20%28arXiv%202510.14371%29/) under its original name. From this directory, run

```sh
lake build
lake env lean -j1 Audit.lean
```

Lake resolves the sibling via [lakefile.toml](lakefile.toml) and pins external dependencies in [lake-manifest.json](lake-manifest.json). The first build needs the dependency sources or a local cache.

```lean
import LiuUniformization
open KahlerRigidity.Liu.ParallelComplexStructure LiuUniformization
#print LiuTheorem11
#print PolynomialChart
#check theorem_1_1_of_radial_limit
#check finite_uniformization_test
#print axioms theorem_1_1_of_radial_limit
```

[Audit.lean](Audit.lean) checks all 26 local modules and the 154 imported rigidity modules, including private and generated declarations. It accepts only `propext`, `Classical.choice` and `Quot.sound`. [Verification.txt](Verification.txt) records the axiom audit and the signatures with the extra hypotheses. These checks apply to the stated propositions.

This project was developed with AI assistance. Adaptations in the shared geometry library carry the applicable [license](licenses/PoincareLib-LICENSE.txt) and [notices](licenses/PoincareLib-NOTICE.txt).
