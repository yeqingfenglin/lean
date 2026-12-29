# Proof guide

## Theorem 1.8 on a fixed ball

Fix a connected complete Kähler manifold of complex dimension $n$ with nonnegative holomorphic bisectional curvature. Suppose that

$$
\dim_{\mathbb C} O_d(X) \ge \binom{n-1+d}{d}+1 .
$$

On a compact connected complex manifold every holomorphic function is constant. Evaluation at one point would give an injection into $\mathbb C$, contradicting this inequality. [DimensionRigidity.lean](KahlerRigidity/CheegerColding/DimensionRigidity.lean) uses this observation to remove the noncompactness assumption.

### 1. Amplifying the number of independent functions

[SourceRank.lean](KahlerRigidity/CheegerColding/SourceRank.lean) chooses a chart with as many growth coordinates as possible in a given nonempty open set. If one coordinate is missing, maximality forces the derivative of every growth function in that coordinate direction to vanish locally. The functions then depend on at most $n-1$ complex variables in the chart. The three-circle estimate makes the degree-$d$ jet injective, giving the forbidden upper bound $\binom{n-1+d}{d}$.

There is thus a tuple $F$ of $n$ functions of growth at most $d$ with invertible complex derivative at some point. Its image contains a nonempty open set. A polynomial vanishing on this image is identically zero. [Amplification.lean](KahlerRigidity/CheegerColding/Amplification.lean) applies this observation to monomials of total degree at most $\ell$. In particular,

$$
\dim_{\mathbb C}O_{d\ell}(X) \ge \binom{n+\ell}{\ell} \ge \frac{\ell^n}{n!}.
$$

### 2. A weighted peak in a prescribed ball

Fix $R>0$ and a positive integer $t$. Put $a=8(d+1)t/R$ and $\tau=a^2/16$. For nonzero $f\in O_{dt^2}(X)$ set

$$
W(z)=|f(z)|^2\exp(-\tau d_g(p,z)^2).
$$

The [three-circle estimate](KahlerRigidity/LiuThreeCircle.lean) bounds the maximum modulus at radius $Ru$ by $u^{dt^2}$ times the maximum at $R$ for $u\ge1$. Since $\log u\le u^2-1$ and $2dt^2\le \tau R^2$, the outer region cannot improve the maximum of $W$ on the closed $R$-ball. [WeightedGrowth.lean](KahlerRigidity/CheegerColding/WeightedGrowth.lean) obtains a global peak $x$ there with $f(x)\ne0$.

### 3. Excluding a nearby zero

For a zero $q$ let $r(z)=d_g(q,z)$ and consider $W(z)\exp(a r(z))/r(z)$ on the closed ball about $q$ of radius $1/a$. The quotient extends continuously by zero at $q$ because $f$ is locally Lipschitz. At an interior positive maximum one can take logarithms. The radial correction is $\phi(r)=ar-\log r$, decreasing when $ar<1$.

Two support estimates justify the maximum test even at cut points.

* [ComplexSupport.lean](KahlerRigidity/CheegerColding/ComplexSupport.lean) constructs a smooth upper support for $d_g(p,\cdot)^2$ whose Hessian trace on $(V,JV)$ is at most $8|V|^2$. The paired second variation uses nonnegative bisectional curvature. At the pole the proof uses normal coordinates.
* [PeakRadial.lean](KahlerRigidity/CheegerColding/PeakRadial.lean) shifts $q$ by the fraction $ar/2$ of the minimizing segment to the contact point. Put $L=(1-ar/2)r$. For a smooth upper support $\rho$ of the radius and the terminal velocity $V$ of length $L$, one has $d\rho(V)=L$ and $\operatorname{tr}_{V,JV}\nabla^2\rho\le L$. Since $\phi$ decreases, $\phi(\rho)$ touches from below. Its trace is at least

$$
\frac{L^2+(ar-1)rL}{r^2}=\frac{aL}{2}>8\tau L^2.
$$

The trace of $\log |f|^2$ is zero at every nonzero value. The preceding strict inequality makes the trace of the smooth lower test positive at its local maximum, a contradiction. [PeakContact.lean](KahlerRigidity/CheegerColding/PeakContact.lean) proves the differential inequality. [PeakZero.lean](KahlerRigidity/CheegerColding/PeakZero.lean) compares the value at $x$ with the outer sphere and rules out any zero with $a\,d_g(q,x)\le e^{-2}$.

### 4. Sampling and volume

Every net of the closed $R$-ball with mesh $r=R/(8(d+1)e^2t)$ detects every nonzero member of $O_{dt^2}$. Evaluation at the net is injective, so its cardinality bounds the complex dimension from above. This is the theorem [holomorphic_sampling](KahlerRigidity/CheegerColding/MaximalVolume.lean).

The [Ricci comparison](KahlerRigidity/CheegerColding/RicciTransport.lean) gives Bishop–Gromov. The small-ball density limit at a fixed center, comparison at neighboring centers, and compactness give a lower volume estimate at all sufficiently small radii on the prescribed ball. The constant is independent of $R$. The largest permitted mesh can depend on $R$. [SmallPacking.lean](KahlerRigidity/CheegerColding/SmallPacking.lean) packs disjoint half-radius balls to obtain a net $S$ satisfying

$$
|S|\,c_n r^{2n}\le \operatorname{Vol}_g B(p,2R).
$$

Choose $t$ sufficiently large **after** fixing $R$. The lower bound in step 1 with $\ell=t^2$ gives $t^{2n}/n!\le |S|$. The powers of $t$ cancel. [SamplingVolume.lean](KahlerRigidity/CheegerColding/SamplingVolume.lean) gives a lower bound proportional to $R^{2n}$ with a positive constant independent of $R$. Comparison after changing centers gives a single lower bound for all balls. No uniform injectivity radius is assumed.

## Theorem 1.8 via measured compactness

The [second proof](Compactness/Applications/KahlerFamilies.lean#L127) starts from the same dimension threshold and assumes that maximal volume growth fails. [Compactness at infinity](Compactness/CheegerColding/CompactnessAtInfinity.lean) extracts a pointed measured limit and a regular point. The [diagonal sequence](Compactness/CheegerColding/BlowDownDiagonal.lean) realizes a Euclidean tangent on the original manifold with ordinary volume ratios tending to zero. Full-dimensional Euclidean volume convergence excludes $k=2n$.

The [Euclidean model](Compactness/Applications/KahlerCompactness.lean#L122) is chosen before the growth order. For each $d$, one subsequence gives independent limit polynomials for the entire growth space. [Passing to squares](Compactness/Applications/KahlerLimitSpace.lean) uses the same approximants at order $2d$. The [real-coordinate argument](CheegerColding.md#why-real-coordinates-suffice) bounds the dimension by $\binom{\lfloor k/2\rfloor+d}{d}\le N_3$, contradicting the threshold. The [dependency audit](Compactness/Audit.lean) checks that this proof is independent of the fixed-ball argument.

## Theorem 1.9 at linear growth

For growth order one, [LinearGradientSlope.lean](KahlerRigidity/CheegerColding/LinearGradientSlope.lean) propagates a local slope bound to all pairs of points by applying three-circle comparison outwards and then inwards at a new center. The Cauchy–Riemann equations identify the infinitesimal Lipschitz constant with the norm of the gradient of the real part. [LinearGradient.lean](KahlerRigidity/CheegerColding/LinearGradient.lean) proves that the latter is constant. The imaginary part has the same gradient length.

The real and imaginary parts are harmonic. The Bochner identity and nonnegative Ricci curvature give zero Hessian. [AffineRay.lean](KahlerRigidity/CheegerColding/AffineRay.lean) and [AffineHolomorphic.lean](KahlerRigidity/CheegerColding/AffineHolomorphic.lean) yield, for any tuple $F$ of these functions and every $p$,

$$
F(\exp_p v)=F(p)+dF_p(v).
$$

The exponential map is surjective. A growth tuple regular somewhere has image with interior. At every base point the formula identifies that image with an affine subspace, so the real differential is onto. Equal real dimensions give injectivity of the differential. Surjectivity of exponential parameters now proves bijectivity of $F$. The real derivative factors through the complex chart derivative, which implies that the complex derivative is onto as well. [RayCoordinates.lean](KahlerRigidity/CheegerColding/RayCoordinates.lean) and [ProperCoordinates.lean](KahlerRigidity/CheegerColding/ProperCoordinates.lean) give regularity and a holomorphic inverse.

The argument depends on the linear growth order. For higher degrees the package proves maximal growth and retains the uniformization implication as an explicit hypothesis. A separate checked criterion proves that any proper holomorphic map to $\mathbb C^n$ with everywhere invertible differential is a biholomorphism. Constructing such a map in general remains open in this formalization.
