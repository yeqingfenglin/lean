# Proof guide

The [numbered index](PaperIndex.md) lists the statements. The compactness proof of §4 and the splitting proof of §3 give the main entry points. We include the independent sampling and curvature proofs to explain their separate dependencies.

## From a closed Kähler form to the main theorems

In `KahlerRigidity.PaperSupplement`, [StandardCheck.lean](Compactness/Applications/StandardCheck.lean) starts with a connected $T_3$ space carrying a smooth real manifold structure and a complex manifold structure, a Riemannian metric $g$ and a smooth orthogonal $J$ with $J^2=-1$. The complex charts are smooth as real maps near their centers, have injective differentials at the centers and satisfy $dc\circ J=i\,dc$ nearby. Assume that $\omega(u,v)=g(Ju,v)$ is closed, that the intrinsic distance is complete and that the appropriate curvature sign holds on the $(1,0)$ tangent space.

[ClosedFormCheck.lean](Compactness/Applications/ClosedFormCheck.lean) expresses `HermitianData.Closed` by the cyclic formula for $d\omega$ on smooth vector fields. The chart equations in `HermitianData.Compatible` give vanishing of the Nijenhuis tensor in `N_zero`. The cyclic identity and closedness then give $\nabla J=0$ in `parallel`. The construction `toParallel` supplies the parallel complex structure used throughout the proofs. Conversely, `closed_of_parallel` and `compatible_of_atlas` recover these two conditions from the parallel structure and its atlas compatibility.

For Definitions 1.1 and 6.1, [CurvatureCheck.lean](Compactness/Applications/CurvatureCheck.lean) uses `ComplexCurvature.eigenspace_iff` to write every vector in the $+i$ eigenspace as $u-iJu$. Under this lift the Hermitian pairing gains a factor of two. The curvature numerator and each term of the denominator gain a factor of four. Thus `bisectional_iff` and `sectional_iff` preserve every lower bound $c$, including zero.

[IntrinsicCheck.lean](Compactness/Applications/IntrinsicCheck.lean) expands growth membership at integral and real orders in `integral_membership` and `real_membership`. Its theorems `intrinsic_main`, `intrinsic_large_order` and `intrinsic_sectional` use the metric space and Levi-Civita connection of $g$, with the Borel structure and Riemannian volume in the volume statements. The proofs from a closed fundamental form in [StandardCheck.lean](Compactness/Applications/StandardCheck.lean) conclude the following results.

- `from_closed_main` proves the dimension bound and equality criterion of Theorem 1.5 and the implications of Theorems 1.6, 1.8 and 1.9. Each dimension threshold asks for one base point and one positive integral order. The isometry and the biholomorphism conclusions include holomorphicity in both directions.
- `from_closed_large_order` proves Theorem 1.7. For each $c>0$ there is a cutoff such that one real order $a$ at or above the cutoff with $\dim O_a\ge c a^n$ suffices.
- `from_closed_sectional` proves the upper bound and equality criterion of Theorem 6.2 under nonnegative holomorphic sectional curvature.

Some intermediate lemmas describe conditional steps. For example, [`theorem_1_6_of_splitting`](KahlerRigidity/CoverLift.lean) takes a splitting principle, [`second_rigidity_of_limit_alternative`](KahlerRigidity/Manifold.lean) takes a limit alternative and a uniformization implication, and [`theorem_1_9_of_uniformization`](KahlerRigidity/CheegerColding/DimensionRigidity.lean) takes a uniformization implication. For the proofs from the geometric hypotheses see [PaperDeckRigidity.lean](KahlerRigidity/PaperDeckRigidity.lean), [SectionFourPaper.lean](Compactness/Applications/SectionFourPaper.lean) and [SecondRigidity.lean](Compactness/Applications/SecondRigidity.lean). Neither background conjecture in §1 is an input to these results.

## Theorem 1.8 on a fixed ball

Fix a connected complete Kähler manifold of complex dimension $n$ with nonnegative holomorphic bisectional curvature. For positive integers $n,d$, suppose that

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

The [Jacobian proof](Compactness/Applications/KahlerFamilies.lean#L127) starts from the same dimension threshold and assumes that maximal volume growth fails. [Compactness at infinity](Compactness/CheegerColding/CompactnessAtInfinity.lean) extracts a pointed measured limit and a regular point. The [diagonal sequence](Compactness/CheegerColding/BlowDownDiagonal.lean) realizes a Euclidean tangent on the original manifold with ordinary volume ratios tending to zero. Full-dimensional Euclidean volume convergence excludes $k=2n$.

The [Euclidean model](Compactness/Applications/KahlerCompactness.lean#L122) is chosen before the growth order. For each $d$, one subsequence gives independent limit polynomials for the entire growth space. [Passing to squares](Compactness/Applications/KahlerLimitSpace.lean) uses the same approximants at order $2d$. The [real-coordinate argument](CheegerColding.md#why-real-coordinates-suffice) bounds the dimension by $\binom{\lfloor k/2\rfloor+d}{d}\le N_3$, contradicting the threshold. The [dependency audit](Compactness/Audit.lean) checks that this proof is independent of the fixed-ball argument.

The [polynomial comparison in §4.2](Compactness/Applications/SectionFour.lean) uses the same model and follows the paper's two cases. The [rescaling argument](Compactness/Applications/MixedLimitRescale.lean) puts the compressed complex structures on a single real plane. [MixedLimitBridge.lean](Compactness/Applications/MixedLimitBridge.lean) applies that choice to varying finite-dimensional subspaces on one source manifold. It represents their limits as polynomials in real variables and complex variables. The approximants for the squares have growth at most $2d$ and use the same coordinates.

On the mixed polynomial space, [MixedLaplacian.lean](KahlerRigidity/MixedLaplacian.lean) gives the partial Laplace identities for each polynomial and its square. These imply that the sum of the squares of its first derivatives in the real variables vanishes. When there is only one real variable, the polynomial is independent of it. With two or more, [ConjugateSpace.lean](KahlerRigidity/ConjugateSpace.lean) considers the space and its coefficientwise conjugate. The intersection is independent of every real variable, and the sum lies in the partial harmonic kernel. The two bounds and the dimension formula for a sum give the contradiction at $N_3+1$. The theorem is `theorem_1_8_section_four`.

### The comparisons in §§4.1 and 4.2 on the same limit space

The [geometric argument](Compactness/Applications/SectionFourDimension.lean) first bounds the Hausdorff dimension of the entire limit by $2n-1$. This step uses [radial extension, repeated blow-ups and splitting](CheegerColding.md#dimension-of-the-entire-collapsed-limit). In every nonempty open set one finds a regular point. A full-dimensional tangent would force noncollapse of the sequence defining the limit and give Hausdorff dimension $2n$. The diagonal therefore gives a Euclidean model of dimension $k\le2n-1$.

[SectionFourIdentification.lean](Compactness/Applications/SectionFourIdentification.lean) proves `lemma_4_1_and_4_3`. Start with rescalings of one noncompact manifold at scales tending to infinity and comparison maps to realize the Euclidean limit. For each $i$ take $V_i\subseteq O_d(X,p_i)$ of dimension at least $r$. Lemma 4.1 gives a single strictly increasing $\phi$ and an $r$-dimensional space $W$ of harmonic polynomials of degree at most $d$ on $\mathbb R^k$. For each $f\in W$ there are $f_i\in V_{\phi(i)}$ converging to $f$ on compact sets and on moving balls. For $n+1\le k\le 2n-1$ one orthogonal identification with $\mathbb C^{k-n}\times\mathbb R^{2n-k}$ works for all of $W$ and its squares. Its construction uses the compression of the complex structure on the fixed source.

The subsequence matters when the comparison maps are prescribed. In [AlternatingCheck.lean](Compactness/Applications/AlternatingCheck.lean), take $X=\mathbb C\times\mathbb{CP}^1$, fix $q$ in the second factor and set $R_i=i+1$. Sample at $(R_i z,q)$ for even $i$ and at $(R_i\bar z,q)$ for odd $i$. The normalized measured limit is the plane along the full sequence (`Alternating.measured`). Every member of $O_1(X)$ is affine in the first coordinate. Values at $0$ and $1$ determine the limiting constant and slope of the sampled functions. The two limits at $\sqrt{-1}$ force that slope to vanish (`Alternating.only_constants`). Thus even pointwise convergence along the full sequence gives only constants. The space $O_1(X)$ has dimension two and a common subsequence recovers a two-dimensional limit (`Alternating.no_two_dimensional_limit` and `Alternating.subsequence_matters`). The theorem `Alternating.aligned_samples` shows what changes when we can adjust the directions. For a consistent choice of orientation the pullbacks of $a+bw/R_i$ are exactly $a+bz$ for every $i$.

For Lemma 4.3, the very same $f_i$ give $f_i^2\to f^2$ on this subsequence. The growth estimate is $f_i^2\in O_{2d}(X,p_{\phi(i)})$. The example `Alternating.square_needs_degree_two` proves that squaring the coordinate on $\mathbb C\times\mathbb{CP}^1$ gives a function in $O_2$ outside $O_1$. The joint argument proves the harmonic and mixed conclusions for $f^2$ directly, even when $f=0$ and the span of its square has dimension zero.

[SectionFourFunctions.lean](Compactness/Applications/SectionFourFunctions.lean) uses this extraction in both cases of the paper. In §4.1 one counts dimensions before studying the conjugate intersection. In [Lemma 2.9](KahlerRigidity/PaperAuxiliaryDimension.lean) the partial Laplacian on $p$ complex and $q>0$ real variables gives the dimension $\binom{p+q+d}{p+q}-\binom{p+q+d-2}{p+q}$ for $d\ge2$. At $d<2$ it kills every polynomial of the allowed degree. At $q=0$ the dimension is $\binom{p+d}{d}$ for all $d$. In particular [`no_real_variables`](Compactness/Applications/BoundaryCheck.lean) gives $3$ at $(p,q,d)=(1,0,2)$, where the printed difference would give $2$. For Remark 2.10 take $p=0$ and use [`harmonic_dimension_zero`](KahlerRigidity/PaperLiuThreshold.lean) for the point case $q=0$. [SectionTwoCorrections.lean](Compactness/Applications/SectionTwoCorrections.lean) combines these cases in `lemma_2_9_all` and `remark_2_10_all`. The bounds `remark_2_11_i_all` and `remark_2_11_ii_all` include degree zero.

[Remark 2.11](KahlerRigidity/PaperAuxiliaryBounds.lean) gives $2^q d^{q-1}$ in the real case and $2^{p+q}d^{p+q-1}$ in the mixed case for $q,d\ge 1$. Both restrictions matter. In [BoundaryCheck.lean](Compactness/Applications/BoundaryCheck.lean), `positive_order_needed` uses $\dim\mathcal H_0(\mathbb R^2)=1$ while $C\,0^{2-1}=0$. The proof `real_variable_needed` uses $p=1,q=0$, where $d+1$ exceeds any fixed $C d^0$ for large $d$. In §4.1 the relevant dimensions are bounded by $C(n)d^{n-1}$ at positive order. A single order larger than $C(n)/c$ contradicts the lower bound $cd^n$.

In [Remark 4.2](KahlerRigidity/PaperLiuThreshold.lean), `candidate_maximum` gives $\binom{n+d}{n}-\binom{n+d-2}{n}$ for $n,d\ge1$, attained already at $k=n$. Excluding every candidate requires a strict inequality. The first sufficient integer from this comparison adds one to that maximum (`liuThreshold_eq`). It exceeds $N_3+1$ by $\binom{n+d-2}{d-1}$ (`liuThreshold_gap`). At $n=d=2$ the maximum is $5$, this sufficient integer is $6$ and the improved threshold is $4$ ([`liu_maximum_test`, `sharp_test`](Compactness/Applications/BoundaryCheck.lean)).

For real $a\ge 1$, the inclusion $O_a(X)\subseteq O_{\lceil a\rceil}(X)$ and $\lceil a\rceil\le 2a$ give the same criterion with the constant $c/2^n$ at the next integer. [LiuCriterion.lean](Compactness/Applications/LiuCriterion.lean) applies §4.1 to this integer. When $n=0$ the volume of every positive-radius ball is the mass of the single point. Separately, for $n\ge 1$ and a fixed integer $d\ge 1$, the universal implication from $\dim O_d\ge cd^n$ to maximal volume growth holds exactly when $cd^n>N_3$. Equality fails by Remark 1.10. In particular $d>2^{n-1}/c$ suffices uniformly in the manifold.

In §4.2, use that $f$ and $f^2$ are harmonic on each real slice. For the purely real case, [Lemma 4.4](KahlerRigidity/PaperConjugation.lean) shows that the intersection with the conjugate space contains only constants. When the mixed space has one real variable, the vanishing square of the derivative gives independence of that variable. With at least two real variables use $Tf(z,x)=\overline{f(\bar z,x)}$. For $Tf=f$, the real derivatives at fixed $x$ have real coefficients in $z$. In the [induction for Lemma 4.5](KahlerRigidity/PaperCoefficientInduction.lean), once all powers above $j$ are gone, the coefficient of $z_1^{2j}$ in the sum of squares is the sum of the squares of the coefficients of $z_1^j$. Induction on the number of complex variables shows they vanish. Descending in $j$ removes all real derivatives. The fixed parts of a member of the intersection therefore depend only on the complex variables.

[PaperIntersection.lean](KahlerRigidity/PaperIntersection.lean) combines these bounds with the dimension of $W+TW$. [SectionFourPaper.lean](Compactness/Applications/SectionFourPaper.lean) gives both `theorem_1_7_paper` and `theorem_1_8_paper`. The second is the version used in Theorem 1.9.

The holomorphic argument uses rescalings of one fixed manifold. The complex coordinates for the mixed case are chosen on the Euclidean tangent. No choice of such coordinates on the singular set is required.

## Theorem 1.9 at linear growth

For growth order one, [LinearGradientSlope.lean](KahlerRigidity/CheegerColding/LinearGradientSlope.lean) propagates a local slope bound to all pairs of points by applying three-circle comparison outwards and then inwards at a new center. The Cauchy–Riemann equations identify the infinitesimal Lipschitz constant with the norm of the gradient of the real part. [LinearGradient.lean](KahlerRigidity/CheegerColding/LinearGradient.lean) proves that the latter is constant. The imaginary part has the same gradient length.

The real and imaginary parts are harmonic. The Bochner identity and nonnegative Ricci curvature give zero Hessian. [AffineRay.lean](KahlerRigidity/CheegerColding/AffineRay.lean) and [AffineHolomorphic.lean](KahlerRigidity/CheegerColding/AffineHolomorphic.lean) yield, for any tuple $F$ of these functions and every $p$,

$$
F(\exp_p v)=F(p)+dF_p(v).
$$

The exponential map is surjective. A growth tuple regular somewhere has image with interior. At every base point the formula identifies that image with an affine subspace, so the real differential is onto. Equal real dimensions give injectivity of the differential. Surjectivity of exponential parameters now proves bijectivity of $F$. The real derivative factors through the complex chart derivative, which implies that the complex derivative is onto as well. [RayCoordinates.lean](KahlerRigidity/CheegerColding/RayCoordinates.lean) and [ProperCoordinates.lean](KahlerRigidity/CheegerColding/ProperCoordinates.lean) give regularity and a holomorphic inverse.

## Theorem 1.9 for curves

[CurveUniformization.lean](KahlerRigidity/CurveUniformization.lean) starts with a nonconstant polynomial-growth holomorphic function. Its lift to the universal cover has finite valence and is proper. Perron exhaustion with a prescribed logarithmic pole and gluing local harmonic conjugates produce a holomorphic function with only one zero. Extracting roots on the simply connected cover yields a global coordinate. A nontrivial finite group of deck transformations on the complex plane would have a fixed point, so this coordinate descends.

In all dimensions [UniformCover.lean](KahlerRigidity/UniformCover.lean) derives finiteness of the universal covering from volume growth and Bishop–Gromov comparison. The cyclic cochain obstruction excludes nonidentity finite-order deck transformations when the cover is contractible. This gives an independent descent argument whenever a biholomorphism of the universal cover with affine space is available.

## The sharp dimension bound and equality

Definition 2.1 uses a maximum over natural numbers. For an arbitrary nonzero holomorphic function, [OrderCheck.lean](Compactness/Applications/OrderCheck.lean) proves that some Taylor coefficient is nonzero (`taylor_separates`) and that there is a first such degree (`finite_vanishing_order`). In the compatible atlas with the intrinsic distance, [PaperCovariant.lean](KahlerRigidity/PaperCovariant.lean) relates vanishing of Taylor coefficients to vanishing of covariant derivatives. Consequently `maximum_iff_nonzero` holds without a growth bound, a curvature sign or completeness. The zero function vanishes to every order and has no such maximum. The extended [order at a point](Compactness/Applications/SectionTwoCorrections.lean) assigns $\infty$ to the zero function. For every holomorphic function, `covariantVanishing_iff_le_orderAt` identifies the condition $\operatorname{ord}_p f\ge j$ with vanishing through order $j-1$ for $j>0$. In Theorem 2.4 the order inequality therefore concerns nonzero functions of polynomial growth. Its applications to the injectivity of the Poincaré–Siegel map and the dimension bound apply to the entire space.

[GrowthRank.lean](Compactness/Applications/GrowthRank.lean) proves finite dimensionality and the cardinal dimension bound at every real order $a\ge 0$. On a compact connected manifold the holomorphic functions are constant. In the noncompact case three-circle comparison makes the Taylor polynomial of degree $\lfloor a\rfloor$ injective on the growth space. Both cases use only nonnegative holomorphic sectional curvature.

For the exact Euclidean value, first apply [Theorem 2.7](KahlerRigidity/PaperAuxiliaryEuclidean.lean) at $\lceil a\rceil$. If $P$ is the resulting polynomial, every fixed evaluation $P(tz)$ is bounded by a constant times $t^a$ for $t\ge 1$. [Interpolation](KahlerRigidity/Coefficients.lean) expresses each coefficient of the dilated polynomial as a linear combination of fixed evaluations. A nonzero coefficient of weight $j$ grows like $t^j$, hence $j\le a$. The converse follows from the growth bound for a sum of monomials. This identifies the **spaces** at $a$ and $\lfloor a\rfloor$ on Euclidean space.

[MaximalRigidity.lean](KahlerRigidity/MaximalRigidity.lean) proves Theorem 1.5 for positive integer orders. The analytic estimate makes the Poincaré–Siegel map injective. Equality forces bijectivity at **every** center, so the leading form can be any prescribed nonzero homogeneous polynomial of degree $d$. The proof proceeds directly from this observation.

1. Three-circle comparison gives $M_f(r)=M_f(1)r^d$ for a nonzero growth function vanishing to order $d$. At a contact point on a sufficiently small sphere, a strict index-form comparison rules out positive curvature anywhere along the radial segment in the complex tangent direction. See [ExtremalRays.lean](KahlerRigidity/ExtremalRays.lean).
2. Normalize initial velocities of shrinking contact segments. [NullTangent.lean](KahlerRigidity/NullTangent.lean) uses compactness of the unit sphere in the tangent space. The limit $u$ is a unit vector of zero holomorphic sectional curvature. For the chart differential $L$ and leading form $P$, [DirectionalJets.lean](KahlerRigidity/DirectionalJets.lean) gives $|P(Lu)|=M_f(1)$. Testing along the exponential gives $|P(Lw)|\le M_f(1)$ for every unit vector $w$.
3. The chart differential is onto already at the first threshold. Indeed, for any proper complex subspace the number of degree-$d$ monomials on it is less than the dimension of the kernel of the lower jet. Choose an extremal whose leading form vanishes there. The maximizing limit must lie outside that subspace. Thus the chart images of the null directions span, and the image of $L$ is complex linear by compatibility with $J$.
4. At equality choose the $d$-th power of the complex linear form dual to an arbitrary unit vector $w$ in these coordinates. [Peaking.lean](KahlerRigidity/Peaking.lean) forces the maximizing direction into the complex line through $w$. Hence all holomorphic sectional curvatures vanish. [Polarization](KahlerRigidity/HolomorphicPolarization.lean) gives zero real curvature tensor.
5. In the flat metric the Jacobi equation gives an isometric differential of the complete exponential. The pulled-back complex structure is parallel for the constant metric. A compatible orthonormal frame gives a [holomorphic exponential](KahlerRigidity/FlatHolomorphic.lean). The map decreases distance from the origin and admits a distance-realizing lift of each point.
6. Pullback injects $O_d(X)$ into the Euclidean growth space. Equality makes the pullback onto. Minimal lifts show that the preimage of a linear function still has linear growth. [Radial descent](KahlerRigidity/RadialDescent.lean) proves this for every smaller order. [LinearIsometry.lean](KahlerRigidity/LinearIsometry.lean) obtains a biholomorphic isometry from the linear coordinates by proving that their metric is translation invariant and choosing an orthonormal complex basis.

## First rigidity for arbitrary positive orders

[FirstRigidity.lean](KahlerRigidity/FirstRigidity.lean) proves Theorem 1.6 via a curvature estimate. The proof retains the dimension count and the flat quotient argument in §3. It proves the following local-to-global curvature assertion for the extremals selected by the count. The splitting proof of the paper follows below.

Suppose $|f(y)|\le C\,\mathrm{dist}(p,y)^d$, with $d\ge1$ and $C>0$. Put $r=\mathrm{dist}(p,\cdot)$ and let $S$ be the closed equality set. On the nonzero locus of $f$ put
$$
F=\frac{\log |f|^2-\log C^2}{2d},\qquad U=\nabla F,\qquad
L\phi=\nabla^2\phi(U,U)+\nabla^2\phi(JU,JU).
$$
Then at every $x\in S$ away from $p$, **all** pairings $R(U,JU,w,Jw)$ vanish. Here $R(a,b,c,e)=\langle R(a,b)e,c\rangle$.

1. [RadialContact](KahlerRigidity/RadialContact.lean) gives $|U|^2=r^{-2}$ at contact. For any smooth lower test of $\log r$ it also gives a nonpositive Hessian trace in its gradient direction and its rotation by $J$. The proof first uses a smooth upper support based at a shifted pole, then removes the shift. [ContactMaximum](KahlerRigidity/ContactMaximum.lean) deduces $L\phi\le0$ at a local maximum relative to $S$. For a strict maximum it takes ordinary maxima of $F+a\phi-\log r$ for small positive $a$. The trace of the Hessian of $F$ vanishes in every complex direction. A small smooth penalty that is positive off the point removes strictness.
2. Put $s=|U|^2$. The function $e^{2F}s$ is one on $S$ away from $p$. [ContactGradient](KahlerRigidity/ContactGradient.lean) computes
$$
L(e^{2F}s)=e^{2F}\left(4|\nabla_U U+sU|^2+2R(U,JU,U,JU)\right).
$$
Nonnegativity and the preceding maximum principle imply $\nabla_U U=-sU$, $\nabla_{JU}U=sJU$ and $R(U,JU,U,JU)=0$.
3. At a null direction $u$ let $T_{ab}=\nabla^2_{a,b}R$. The [second Bianchi calculation](KahlerRigidity/ContactBianchi.lean) gives
$$
(T_{uu}+T_{Ju,Ju})(u,Ju,w,Jw)
 -(T_{ww}+T_{Jw,Jw})(u,Ju,u,Ju)
 =16|R(u,w)u|^2 .
$$
The second term on the left is nonnegative by taking a smooth extension of $u$ with zero covariant derivative at the point. For a unit $w$ the right hand side bounds $2R(u,Ju,w,Jw)^2$ from below. [ContactRadial](KahlerRigidity/ContactRadial.lean) keeps the corrections from differentiating the fields. The weight $e^{2F}$ cancels the rotation and scaling terms from $U$.
4. Suppose $b(F)$ bounds $e^{2F}R(U,JU,w,Jw)$ for all unit $w$ on nearby contacts, with equality at one unit vector. [ContactTest](KahlerRigidity/ContactTest.lean) takes a normal extension $W$ of this vector and tests $e^{2F}R(U,JU,W,JW)-b(F)|W|^2$. Equality in the quadratic form bound cancels the second derivatives of $W$. The resulting scalar inequality is $b''(F)\ge 2 e^{2F}b(F)^2$.
5. For $\rho>0$ maximize
$$
\frac{(1-r^2/\rho^2)^2}{1+\log\rho-\log r}
\,r^2 R(U,JU,w,Jw)
$$
on $S\cap\overline B(p,\rho)$ over unit $w$, assigning zero at the pole. [ContactCompact](KahlerRigidity/ContactCompact.lean) proves attainment by taking a common subsequence for the metric and curvature evaluations. The local curvature bound and the eikonal identity handle the pole. If the maximum $M$ is positive, the maximizing point is interior and
$$
b(t)=M\frac{1+\log\rho-t}{(1-e^{2t}/\rho^2)^2}
$$
touches from above. [ContactCutoff](KahlerRigidity/ContactCutoff.lean) proves $b''(t)<2e^{2t}b(t)^2$ whenever $M>12/\rho^2$. Thus $M\le12/\rho^2$. Letting $\rho$ grow at fixed $r$ proves the assertion in [ContactVanishing](KahlerRigidity/ContactVanishing.lean).
6. At each pole $p$ and for each proper complex subspace of chart directions, the jet count gives an extremal whose leading form vanishes on that subspace. [ContactTangent](KahlerRigidity/ContactTangent.lean) passes the full family of null pairings to a limiting maximizing direction outside the subspace. The common kernel is complex linear. The chart differential is bijective, so the kernel fills the entire tangent space. Polarization gives zero curvature.
7. In the flat case [FlatCoveringDeck](KahlerRigidity/FlatCoveringDeck.lean) turns any collision of the exponential parametrization into a fixed-point-free affine symmetry. The argument of Theorem 3.3 bounds the dimension of the invariant polynomials by $N_3$. This contradicts the dimension hypothesis. [FlatCovering](KahlerRigidity/FlatCovering.lean) proves the resulting isometry and the holomorphicity of the inverse.

### The proof by splitting and translation in §3

[CoverLift.lean](KahlerRigidity/CoverLift.lean) constructs the universal cover, its complete metric, complex atlas, connection and distance lifts. For Lemma 2.6(i), [`lift_invariant_any_codomain`](Compactness/Applications/OrderCheck.lean) deduces $f\circ\pi=(f\circ\pi)\circ\tau$ from $\pi\circ\tau=\pi$ for functions with any codomain. For part (ii), [`lemma_2_6` and `lift_realGrowth`](KahlerRigidity/PaperAuxiliaryCover.lean) use holomorphicity of the projection and its distance inequality to preserve integral and nonnegative real growth orders. Surjectivity of the projection makes pullback injective. The order bound and the count of jets on a product then select a nonconstant extremal on the residual factor.

For Theorem 2.5, compare [Chen, Fu, Yin and Zhu, §3](https://arxiv.org/pdf/math/0311164). Here “non-trivial” means a nonconstant holomorphic function of polynomial growth with $\operatorname{ord}_p f=\deg f$. In [BoundaryCheck.lean](Compactness/Applications/BoundaryCheck.lean), `nonsplitting_curve` specializes Proposition 5.1 to $n=d=1$ to give a complete simply connected nonflat Kähler curve with nonnegative bisectional curvature. A complex line factor would make it flat. On this curve `constant_counterexample` proves that $f=1$ is nonzero with order and degree both zero. Thus the weaker reading $f\ne 0$ would make Theorem 2.5 false. The proof in [ExtremalSplit.lean](KahlerRigidity/ExtremalSplit.lean) works at every positive extremal order.

1. Three-circle equality gives sharp polynomial growth centered at the zero. Use the [heat density](KahlerRigidity/ExtremalSplitKernel.lean) on a Dirichlet exhaustion and the [matrix heat inequality](KahlerRigidity/ExtremalSplitMatrix.lean) along radial parallel tests. The [localized heat moments](KahlerRigidity/ExtremalSplitFrequency.lean) measure a nonnegative defect. A strictly positive value would persist on a ball over a time interval. Passing the cutoff estimates to larger slabs contradicts the sharp growth. [ExtremalSplitRigidity.lean](KahlerRigidity/ExtremalSplitRigidity.lean) gives the null equations.
2. The resulting Euler identities hold for the covariant jets. The [negative homogeneity argument](KahlerRigidity/ExtremalSplitNegative.lean) makes the derivative of the top jet zero. The jet has a nonzero contraction. [ExtremalSplitField.lean](KahlerRigidity/ExtremalSplitField.lean) continues a local parallel field over the simply connected factor. The [two scalar primitives](KahlerRigidity/ExtremalSplitLinear.lean) of the field and its complex rotation give a holomorphic function with bounded gradient and linear growth.
3. [LinearFactor.lean](KahlerRigidity/LinearFactor.lean) uses the two parallel flows to split a complex line isometrically and holomorphically. The level set is again complete, simply connected and Kähler with the required curvature sign. [Theorem 3.1 and Corollary 3.2](KahlerRigidity/PaperSplitting.lean) start at $k=0$ and iterate the passage from $k$ complex Euclidean directions to $k+1$. This proves flatness of the universal cover before applying Theorem 3.3.
4. A deck transformation is a unitary affine map. In an eigenbasis, move the origin to keep the translation only in the fixed subspace of the linear part. [PaperAuxiliaryTranslation.lean](KahlerRigidity/PaperAuxiliaryTranslation.lean) compares coefficients and applies Lemma 3.4 to the remaining translation. Invariant polynomials of dimension at least $N_3+1$ force a fixed point. [Theorem 3.3](KahlerRigidity/PaperDeckRigidityCover.lean) gives triviality of the deck action. [PaperDeckRigidity.lean](KahlerRigidity/PaperDeckRigidity.lean) concludes the proof of Theorem 1.6.

## Further results on polynomial-growth functions

### The polynomial field and the regular sheets

The dimension bound on powers of a regular tuple $F$ makes every polynomial-growth function algebraic over that tuple. [HighGrowthField.lean](KahlerRigidity/HighGrowthField.lean) gives a basis of the resulting field extension with at most $d^n$ elements and a common denominator at each fixed growth order. [Division.lean](KahlerRigidity/Division.lean) proves the polynomial growth of a holomorphic quotient under nonnegative Ricci curvature by harmonic replacement of regularized logarithms and the Cheng–Yau estimate.

[WeightedHolomorphic.lean](KahlerRigidity/WeightedHolomorphic.lean) separates any regular point from all other points of its fiber using functions of growth order $d(n+2)-n$. Thus [HighGrowthFibers.lean](KahlerRigidity/HighGrowthFibers.lean) bounds each regular fiber by the field degree on the original manifold. On a dense open locus, the projection is a proper covering and the joint evaluation map is an open embedding into a prime affine model. Properness here is relative to the indicated locus.

### A smooth strictly plurisubharmonic weight

Write $J_F$ for the Gram determinant of the real and imaginary gradients of $F$. This is the square of the real Jacobian. [JacobianRank.lean](KahlerRigidity/JacobianRank.lean) computes the sum of the two real Hessians of $\log J_F$ in the directions $v$ and $Jv$ as $4\operatorname{Ric}(v,v)$ wherever $J_F>0$. The density
$$
u=J_F\left(1+\sum_i |F_i|^2\right)
$$
therefore has strictly plurisubharmonic logarithm at every regular point. [HighGrowthDensity.lean](KahlerRigidity/HighGrowthDensity.lean) gives the polynomial growth bound with exponent $4n(d-1)+2d$.

At an arbitrary point $x$, maximize $\log u(y)-\operatorname{dist}(x,y)^2$ over regular $y$. The maximizing endpoint stays in the regular set. [Envelope.lean](KahlerRigidity/Envelope.lean) compares smooth upper tests at $x$ and at this endpoint along parallel directions. The second variation and nonnegative bisectional curvature preserve a positive lower bound for the complex Hessian locally, in the viscosity sense.

[RealInverse.lean](KahlerRigidity/RealInverse.lean) proves real smoothness of the inverse holomorphic charts from the original compatibility assumption and the real dimension identity. [LocalPSH.lean](KahlerRigidity/LocalPSH.lean) subtracts a small positive multiple of the squared coordinate norm, proves submean inequalities on complex lines and convolves on a smaller ball. Adding back the quadratic gives a uniform lower bound independent of the approximation tolerance.

[RichbergGlobal.lean](KahlerRigidity/RichbergGlobal.lean) uses locally finite cutoffs and a smooth regularized maximum. Each branch has its own positive scale. The smoothed value is determined by a scalar level equation with strictly negative derivative in the level variable. A supporting hyperplane of the convex level function compares the complex Hessian with a positive weighted average of those of the branches. The final weight lies between the continuous envelope and that envelope plus one. [HighGrowthStrictWeight.lean](KahlerRigidity/HighGrowthStrictWeight.lean) retains the original logarithmic growth coefficient.

### Interpolation at arbitrary points

The [dual estimate](KahlerRigidity/WeightedComplex.lean) for complex data controls the error by the antiholomorphic derivative. [WeightedSolution.lean](KahlerRigidity/WeightedSolution.lean) represents this functional in a real Hilbert space. The [local energy argument](KahlerRigidity/WeightedEnergy.lean), [interior regularity](KahlerRigidity/WeightedRegularity.lean) and [smooth representative](KahlerRigidity/WeightedSmooth.lean) yield an actual holomorphic function.

[JetPoles.lean](KahlerRigidity/JetPoles.lean) adds one regularized logarithmic pole of multiplicity $n+2$ for each interpolation point. These poles are supported away from the antiholomorphic derivative of the compact datum. The error bound and the growth degree are uniform as the regularization radius $r$ decreases. Near each prescribed point the squared error integrated on a ball of radius $4r$ is $O(r^{2n+4})$. [JetMean.lean](KahlerRigidity/JetMean.lean) gives value error $O(r^2)$ and first derivative error $O(r)$. The [jet map](KahlerRigidity/JetInterpolation.lean) has closed range by finite dimensionality. [HighGrowthInterpolation.lean](KahlerRigidity/HighGrowthInterpolation.lean) therefore gives exact interpolation. The resulting growth degree may depend on the location and number of the prescribed points.

## Uniformization under maximal volume growth

[VolumeUniformization.lean](Compactness/Applications/VolumeUniformization.lean) is the uniformization result used in the article. Its geometric assumptions are a complete intrinsic metric with nonnegative holomorphic bisectional curvature and maximal volume growth. The proof builds the proper functions, interpolation data, holomorphic vector fields and global coordinates from these hypotheses. It can be invoked independently of any dimension threshold on growth functions. Compare the properness argument in [Liu, §6, Claim 6](https://arxiv.org/pdf/1501.00681) and the vector field construction in [Liu, §6](https://arxiv.org/pdf/1606.08958v2).

### Separating shells and constructing proper functions

1. [ConePotentialSharp.lean](Compactness/Applications/ConePotentialSharp.lean) supplies smooth approximations to $\tfrac12 r^2$ with control of the Hessian. At a fixed center they are available at all sufficiently large radii. For varying centers they occur at comparable scales. The [weighted equation on a sublevel domain](KahlerRigidity/DomainSolution.lean) uses the pair of weights $\theta+\beta$ and $\theta-\beta$, with $\theta=\varphi-6\log\eta$ and $\beta=-2\log\eta$ for the positive defining function $\eta$. The [boundary calculation](KahlerRigidity/DomainLogWeight.lean) cancels the gradient terms of the shifted adjoint. The local dual estimates give a solution, and local energy estimates and regularity give holomorphic approximants.
2. [ConeShell.lean](Compactness/Applications/ConeShell.lean) inducts on the missing directions in a frame. A coordinate with a large increment separates the point. If all increments are small, a radial potential on a smaller shell supplies another direction. A net gives a finite separating family. The [regularized logarithmic poles](Compactness/Applications/ConePole.lean) and [local and global solves](Compactness/Applications/ConeSolve.lean) give [scale separation](Compactness/Applications/ConeProper.lean) with a fixed growth order. A [finite sampling estimate](KahlerRigidity/GrowthProper.lean) gives a tuple $F$ of global polynomial-growth holomorphic functions such that
   $$
   \operatorname{dist}(p,x)\le\max\{R,C\lVert F(x)\rVert\}.
   $$
   In particular $F$ is proper.
3. Set $U=\log(1+\sum |F_j|^2)$. [ProperWeight.lean](KahlerRigidity/ProperWeight.lean) uses the entire family, with no differential rank hypothesis. The smooth exhaustion $U$ is plurisubharmonic. The [tangent lines](KahlerRigidity/ProperWeightProfile.lean) of $t+1/(1+t)$ with small vertical shifts separate the unit bands from the outside of wider bands. Perturb each by a sufficiently small positive multiple of a strictly plurisubharmonic function from the cone construction. [Local finiteness](KahlerRigidity/ProperWeightPatches.lean) and [Richberg smoothing](KahlerRigidity/ProperWeightStrict.lean) yield a smooth strictly plurisubharmonic $\Phi$ with $U\le\Phi\le U+2$. [VolumeJets.lean](Compactness/Applications/VolumeJets.lean) supplies the hypotheses for weighted interpolation. In particular the polynomial-growth functions separate points and prescribe a full set of local coordinates at any point.

### A holomorphic action on the growth filtration

1. Separate the spaces by [real growth exponent](KahlerRigidity/GrowthExponentSplitting.lean). The [gap above a real degree](KahlerRigidity/GrowthRealGap.lean) controls the kernel of a fixed projection. The [projection estimate](KahlerRigidity/GrowthRealProjection.lean) bounds the error from larger balls to smaller ones. The [radial frequency calculation](Compactness/Applications/RadialFrequency.lean) gives approximate homogeneity with a single potential for all the summands of a given finite splitting.
2. The [vector Bochner inequality](KahlerRigidity/VectorBochner.lean) uses nonnegative bisectional curvature. [VectorSolution.lean](KahlerRigidity/VectorSolution.lean) obtains a square-integrable field from the dual estimate. [Local energy control](KahlerRigidity/VectorEnergy.lean) and [compact approximation](KahlerRigidity/VectorApproximation.lean) permit testing the weak equation with a cutoff times the solution. In the [cutoff argument](KahlerRigidity/VectorClosed.lean) the gradient tends to zero. The resulting weakly holomorphic field acts on every holomorphic function by a [holomorphic operator](KahlerRigidity/VectorHolomorphic.lean). A single tangent vector at each point represents all these actions.
3. [ConeVectorSolve.lean](Compactness/Applications/ConeVectorSolve.lean) uses a [weight](Compactness/Applications/ConeVectorWeight.lean) of the form $a(u/R^2-1/256)$ to suppress the annular cutoff error. [ConeEuler.lean](Compactness/Applications/ConeEuler.lean) turns the weighted estimate into a local Euler action on the growth splitting. [Finite-dimensional correction](KahlerRigidity/UniformEulerFinite.lean) enforces the product rule. The descending images of the finite spaces of possible corrections [stabilize](KahlerRigidity/UniformEulerStable.lean). A compatible sequence gives a [global derivation](KahlerRigidity/UniformEuler.lean) preserving the growth filtration.
4. [UniformDerivation.lean](KahlerRigidity/UniformDerivation.lean) takes the real part of the spectrum on generalized eigenspaces. The product rule and tangency survive, and the resulting positive eigenfunctions contain a proper tuple. [Global transport](KahlerRigidity/UniformDynamicsGlobal.lean) follows from local transport and closedness of the image. The proper coordinates keep each contracting orbit in a compact set for sufficiently negative times. Liouville constancy for functions of nonpositive weight gives a [common attracting point](KahlerRigidity/UniformDynamicsAttractor.lean). Eigenfunctions whose derivatives form a basis there are local coordinates. [Scaling](KahlerRigidity/UniformDynamics.lean) extends their injectivity and surjectivity to a global biholomorphism.

[SecondRigidity.lean](Compactness/Applications/SecondRigidity.lean) chooses the Borel structure internally, obtains the real dimension from the [compatible atlas](KahlerRigidity/AtlasDimension.lean), applies Theorem 1.8 on this metric and then applies uniformization. Its conclusion is a bijection with $\mathbb C^n$ for which both directions are holomorphic.

## Sharpness

[Proposition 5.1](KahlerRigidity/ExampleConnectionSharpness.lean) uses the conformal factor in the distinguished complex coordinate and the standard metric in the remaining coordinates. The proof identifies the intrinsic length distance and the metric used for the monomial count. The abstract bisectional curvature is twice the coordinate expression with the normalization used here. The [infinite family](KahlerRigidity/ExampleFamily.lean) lies on a fixed complex manifold. [ExampleFamilySeparation.lean](KahlerRigidity/ExampleFamilySeparation.lean) distinguishes its parameters up to biholomorphic isometry.

[AttainedDimensions.lean](Compactness/Applications/AttainedDimensions.lean) also treats the endpoint $\lambda=1$ of the metric family. Choose a real orthonormal identification with the complex Euclidean model. Polarization of the quadratic form identifies the endpoint metric with the standard Riemannian metric. This gives the intrinsic distance and completeness. The linear complex chart gives an equivalence with all polynomials of degree at most $d$, so the same metric realizes $N_1$ at every order. The splitting proof of Theorem 1.6 excludes any dimension strictly between this maximum and the value $N_2$ attained by Proposition 5.1.

For [Remark 1.10](KahlerRigidity/CompactFactorSharpness.lean), glue the two affine models with parameter $-1$ for the projective factor. The stereographic transition preserves the inner products and the complex structures. The projection to $\mathbb C^m$ contracts intrinsic distances, and every horizontal slice is isometric. Compactness of the vertical factor implies that holomorphic functions are constant on the fibers. Restricting to one slice and pulling back by projection gives the dimension $N_3(m+1,d)$ for the intrinsic metric. Each ball lies in a cylinder over a Euclidean ball. Integrating the Riemannian density in the two charts bounds the volume by $C r^{2m}$, uniformly in the center. These arguments do not require the explicit formula for distances between different horizontal slices. The [projective identification](Compactness/Applications/ProjectiveLine.lean) gives holomorphic maps in both directions between the sphere model and the space of lines in $\mathbb C^2$.

[SharpThresholds.lean](Compactness/Applications/SharpThresholds.lean) takes $n,d\ge1$ and quantifies over every proposed integer lower bound and all complete connected Kähler manifolds in the stated class. The nonflat metric in Proposition 5.1 rules out each bound $k\le N_2$ for flatness. The projective product rules out each $k\le N_3$ simultaneously for volume growth and biholomorphism. The positive implications then give the three least sufficient bounds.

The sentence in §1.2 just before Theorem 1.7 drops the $+1$ from the volume criterion. The same projective product shows why Theorems 1.8 and 1.9 require $\dim O_d\ge N_3+1$. At $n=d=2$, [`sharp_test`](Compactness/Applications/BoundaryCheck.lean) proves that the largest and second largest attained dimensions are $6$ and $4$. A lower bound of $5$ forces biholomorphic isometry, while $4$ allows a nonflat example. A lower bound of $4$ forces both maximal volume growth and biholomorphism, while $3$ allows failure of both.

## Holomorphic sectional curvature

[Theorem 6.2](KahlerRigidity/SectionalRigidity.lean) proves the sharp upper bound and equality criterion under nonnegative holomorphic sectional curvature. The paper numbers its questions separately. [SectionalQuestions.lean](Compactness/Applications/SectionalQuestions.lean) defines three propositions at a given positive integral order under that curvature sign. `Question_6_1` asks for biholomorphic isometry at $N_2+1$. At $N_3+1$, `Question_6_2` asks for maximal volume growth and `Question_6_3` asks for biholomorphism. Lean proves all three for $d=1$ in arbitrary dimension, since both thresholds then force equality, and for $n=1$ at every positive order, since the sectional sign then implies the bisectional sign. These special cases do not settle the questions for $n,d\ge2$.

There is also a [restriction on the zero directions](Compactness/Applications/SectionalNullity.lean). At $q$ let $V$ be the complex span of the images in chart coordinates of the nonzero vectors $u$ with zero holomorphic sectional curvature. For $d\ge1$, any nonzero function in the kernel of the jet through degree $d-1$ has order and degree $d$. Three-circle equality and contact on shrinking spheres give such a vector where the leading form is nonzero. Restriction to $V$ is therefore injective on this space of leading forms. Counting homogeneous monomials gives
$$
\dim_{\mathbb C} O_d(X)\le N_1(n,d-1)+\binom{\dim_{\mathbb C}V+d-1}{d}.
$$
In particular $N_2+1$ forces $V$ to be the whole coordinate space when $n\ge1$. If $d\le n$ then $N_3+1$ forces the existence of a zero direction at every point. These are necessary conditions. The general questions are left open here.
