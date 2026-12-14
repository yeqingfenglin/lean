import KahlerRigidity
import LiuUniformization.Volume
import LiuUniformization.Degree
import LiuUniformization.RadialLimit

/-!
# The maximal-volume-growth case of Yau's uniformization problem

Target: Gang Liu, On Yau's uniformization conjecture, arXiv:1606.08958v2,
Theorem 1.1. The target is a proposition. The result proved here from the
geometric hypotheses needs additional affine and radial limit data, all
shown explicitly in the statement of `theorem_1_1_of_radial_limit`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
open PoincareMT Filter MeasureTheory Metric Module LiuUniformization
open scoped Manifold ContDiff Bundle Topology

namespace LiuUniformization

variable {N : ℕ} {X : Type*} {A : Subalgebra ℂ (X → ℂ)} {V : Submodule ℂ A}

/-- The nonconstant basis entries cannot equal their value at the center
everywhere. -/
theorem basis_nonconstant (b : Basis (Option (Fin N)) ℂ V)
    (hb : (b none).val = 1) (p : X) (i : Fin N) :
    ∃ x : X, (b (some i)).val.val x ≠ (b (some i)).val.val p := by
  by_contra! h
  let c := (b (some i)).val.val p
  have he : b (some i) = c • b none := by
    apply Subtype.ext
    change (b (some i)).val = c • (b none).val
    rw [hb]
    apply Subtype.ext
    funext x
    change (b (some i)).val.val x = c * 1
    rw [mul_one]
    exact h x
  have hh := congrArg (b.coord (some i)) he
  rw [map_smul] at hh
  simp [Basis.coord_apply] at hh

end LiuUniformization

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding

variable {m n d N M : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

/-- The intended statement, including the growth of the forward coordinates.
Noncompactness follows from the volume hypothesis in this dimension.
This definition is not a proof of the proposition. -/
def LiuTheorem11 (K : ParallelComplexStructure D) (n : ℕ) [ConnectedSpace X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] : Prop :=
  K.AtlasCompatible n → m+1 = 2*n →
  MetricComplete g → (∀ x y, dist x y = (g.edist x y).toReal) →
  K.NonnegativeBisectional → MaximalVolumeGrowth g.volumeMeasure n →
  ∀ p : X, ∃ d : ℕ, PolynomialChart n p d

variable [ConnectedSpace X]

/-- A proved consequence of the geometric assumptions. The real degree of
every nonconstant polynomial-growth holomorphic function is at least one. -/
theorem nonconstant_degree_ge_one
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hvol : MaximalVolumeGrowth g.volumeMeasure n)
    {f : X → ℂ} (hf : f ∈ O n p d) (hn : ∃ x, f x ≠ f p) :
    1 ≤ sInf (exponents p f) := by
  let _ : NoncompactSpace X := hvol.noncompact (by omega)
  let _ : ProperSpace X := proper_of_complete hc hd
  obtain ⟨ht,hl⟩ := K.estimates ha (by omega) hc hd hb
  exact degree_ge_one hl (ht p) hf.1 (MDifferentiable.continuous hf.1)
    ⟨_,HasGrowth.mem_exponents hf.2⟩ hn

/-- Reduction through the action of the inward radial vector field in
Section 6. The test space Y needs no topology. The limit identities are
pointwise, including the one for the action on nonconstant functions. -/
theorem theorem_1_1_of_radial_limit {Y : Type*}
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hvol : MaximalVolumeGrowth g.volumeMeasure n)
    {f : Fin M → holomorphicAlgebra n (X := X)}
    {V : Submodule ℂ (holomorphicAlgebra n (X := X))}
    (hf : AffineEmbedding n f) (hs : withConstants f = V)
    (hg : ∀ u ∈ V, u.val ∈ O n p d)
    (b : ℕ → Basis (Option (Fin N)) ℂ V) (h1 : ∀ k, (b k none).val = 1)
    (L : ℕ → Module.End ℂ V) (ht : ∀ x, ∀ᶠ k in atTop, AgreesAt (V := V) (L k) x)
    (q : ℕ → Y → X) {v : Option (Fin N) → Y → ℂ} (hv : LinearIndependent ℂ v)
    (hlim : ∀ i y, Tendsto (fun k => (b k i).val.val (q k y)) atTop (𝓝 (v i y)))
    (hact : ∀ i y, Tendsto (fun k => (L k (b k (some i))).val.val (q k y)) atTop
      (𝓝 ((-2 * Complex.ofReal (sInf (exponents p (b 0 (some i)).val.val))) * v (some i) y))) :
    PolynomialChart n p d := by
  let _ : FiniteDimensional ℂ V := Module.Finite.of_basis (b 0)
  refine chart_of_radial_limit (V := V) hf hs hg b h1 L ht q hv hlim
    (w := fun i => -2 * Complex.ofReal (sInf (exponents p (b 0 (some i)).val.val))) ?_ hact
  intro i
  have h := K.nonconstant_degree_ge_one ha hdim hc hd hb hvol
    (hg _ (b 0 (some i)).property) (basis_nonconstant (b 0) (h1 0) p i)
  simp only [Complex.mul_re,Complex.neg_re,Complex.re_ofNat,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  linarith

omit [MeasurableSpace X] [BorelSpace X] in
/-- The earlier linear-growth proof also gives a chart with its degree
recorded, without any extra input from a cone or an affine embedding. -/
theorem polynomial_chart_linear
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hsize : n+1 ≤ finrank ℂ (O n p 1)) :
    PolynomialChart n p 1 := by
  have hn : N₃ n 1 = n := by rw [N₃,Nat.choose_one_right]; omega
  obtain ⟨F,hf,hbij,hr⟩ := K.linear_growth_coordinates ha hdim hc hd hb
    (p := p) (by rwa [hn])
  have hF := differentiable_of_coordinates hf
  exact ⟨Equiv.ofBijective F hbij,hF,holomorphic_inverse_of_bijective_regular hF hbij hr,hf⟩

/-- Interface to the dimension theorem of Chu, Deng, Hao and Li. The
argument `liu` remains explicit until the affine and radial constructions
are derived from geometry. -/
theorem theorem_1_9_of_liu
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (liu : K.LiuTheorem11 n)
    (hsize : (n-1+d).choose d + 1 ≤ finrank ℂ (O n p d)) :
    ∃ k : ℕ, PolynomialChart n p k :=
  liu ha hdim hc hd hb (K.theorem_1_8 ha hdim hc hd hb hsize) p

end KahlerRigidity.Liu.ParallelComplexStructure
