# Three-circle and gradient estimates

This guide describes the source estimates used in the [rigidity paper](README.md) and the [uniformization project](../Uniformization%20under%20maximal%20volume%20growth%20%28Gang%20Liu%2C%20arXiv%201606.08958%29/). The [compactness proof](Compactness/README.md) constructs the Euclidean model used in [the limit argument](CheegerColding.md).

## Using both estimates

Import `KahlerRigidity.LiuApplications`. With the geometric data and hypotheses
of `KahlerRigidity.Liu.ParallelComplexStructure.estimates`, the following lines
supply the arguments used by the moving-center and fixed-center proofs.

```lean
obtain ⟨ht, hg⟩ := K.estimates ha hm hc hd hb
have hThreeCircle := ht p
have hInterior := hg.interior p
```

* `K` is a smooth parallel orthogonal endomorphism with square minus the
  identity for the Levi-Civita connection of the real Riemannian metric.
  The complex atlas is modeled on `Fin n → ℂ`. The condition `ha` says
  the preferred complex charts are real smooth with complex-linear
  differential relative to `K.J`.
* The combined theorem takes a connected noncompact manifold of real
  dimension `m + 1`, with `hm : 0 < m` and metric completeness `hc`.
  The condition `hd` identifies the distance used by the growth spaces with
  the intrinsic Riemannian distance.
* `hb : K.NonnegativeBisectional` is the sign condition on
  `D.curvatureTensor x u (K.J x u) v (K.J x v)`. The proofs of
  `K.sectional_nonneg` and `K.ricci_nonneg` use this same tensor.
* `ht` gives `ThreeCircle p (holomorphicAlgebra n)` for every center.
  `hg` gives `CheegerColding.UniformGradient (holomorphicAlgebra n)`
  with one constant for all centers and radii. The pair at a fixed point
  is also available as `K.estimates_at ha hm hc hd hb p`.

## Gang Liu's three-circle inequality

[LiuThreeCircle.lean](KahlerRigidity/LiuThreeCircle.lean) proves the forward
implication in [Liu's three-circle theorem](https://arxiv.org/abs/1308.0710).
Its curvature hypothesis is nonnegative holomorphic sectional curvature.
The local result applies on a connected complete manifold, including the
compact case. For a holomorphic function on the open ball of radius T
which is nonzero somewhere on that ball, write M(r) for the maximum of
its modulus on the closed ball of radius r.

* `K.threeCircle_log_on` gives the three-radius interpolation inequality
  for 0 < r ≤ s ≤ R < T with r < R.
* `K.threeCircle_convexOn` states convexity of t ↦ log M(exp t) on
  t < log T using Mathlib's `ConvexOn`.
* On a noncompact manifold, `K.threeCircle` gives the full annular power
  comparison for global holomorphic functions and every real slope.
  `K.threeCircle_log` gives the corresponding logarithmic inequality.
* `K.orderBound`, `K.finite_O` and `K.dimension_le` use a centered
  chart and Taylor jets. They give finite dimensionality and the upper
  bound (n + d choose d) for growth order d. The estimates
  `Liu.ratio_monotone` and `Liu.ratio_antitone_degree` give opposite
  monotonicities at the vanishing order and the infimum of the growth
  exponents. When the two agree at k, `Liu.extremal_maxModulus` gives
  M(r) = M(1) rᵏ for every r > 0.

The index comparison in [LiuRadial.lean](KahlerRigidity/LiuRadial.lean)
uses the tangent to the minimizing geodesic and its parallel complex
rotation. [LiuDistance.lean](KahlerRigidity/LiuDistance.lean) moves the
pole by ε/2 to produce a smooth local upper support for distance minus ε
even at a cut point. Its logarithm has strictly negative Hessian trace on
the selected complex line. The corresponding trace of log |f|² vanishes
off the zero set. The annular maximum argument takes the logarithm only
near a nonzero contact point. The converse curvature characterization
is outside this project.

## Cheng–Yau gradient estimate

[ChengYau.lean](KahlerRigidity/ChengYau.lean) is independent of the complex
structure. On a complete connected real manifold of dimension m + 1 ≥ 2,
assume Ric ≥ −m k² g everywhere, with k ≥ 0. Let u be smooth, harmonic
and positive on the open ball B(p, 2R). For dist(p, x) ≤ R,

* `ChengYau.log_gradient_le` gives |∇ log u|(x) ≤ C₊(m) (1/R + k).
* `ChengYau.gradient_le_of_ricci_lower` gives
  |∇u|(x) ≤ C₊(m) (1/R + k) u(x).
* Under Ric ≥ 0, `ChengYau.gradient_le_of_abs_le` gives |∇u|(x) ≤ C(m) M/R
  for a signed harmonic function with |u| ≤ M on B(p, 2R).
  `positive_harmonic_const` and `sublinear_harmonic_const` give two
  global Liouville theorems.

The proof applies the domain Li–Yau inequality to a stationary heat solution.
It obtains distance supports from Ricci comparison and fixes one smooth cutoff
profile. The constants depend only on dimension. No optimality is claimed.
[ChengYauMetric.lean](KahlerRigidity/ChengYauMetric.lean) integrates along a
minimizing segment and applies the result to the harmonic real and imaginary
parts of global holomorphic functions. This yields
|f(x) − f(y)| ≤ C M dist(x, y)/r for x, y in the closed ball of radius r
when |f| ≤ M on the closed ball of radius 2r.
