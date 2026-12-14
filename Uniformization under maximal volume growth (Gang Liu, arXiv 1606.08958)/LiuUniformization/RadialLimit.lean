import LiuUniformization.Sample
import LiuUniformization.CoefficientLimit

/-!
# From the radial limit on functions to global coordinates

A limit is only tested through values of a basis and of its images.
No convergence of the matrices, no spectrum bound for a finite-scale
operator, and no completeness of a holomorphic flow are assumed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
open Module Filter KahlerRigidity
open scoped Topology Manifold

namespace LiuUniformization

variable {n N m d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {p : X}
  {V : Submodule ℂ (holomorphicAlgebra n (X := X))}
  {f : Fin m → holomorphicAlgebra n (X := X)}

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
/-- The finite-dimensional passage to (6.2). For the inward radial
field the numbers w are negative multiples of the homogeneous degrees. -/
theorem block_limit {Y : Type*}
    (b : ℕ → Basis (Option (Fin N)) ℂ V) (L : ℕ → Module.End ℂ V)
    (q : ℕ → Y → X) {v : Option (Fin N) → Y → ℂ} (hv : LinearIndependent ℂ v)
    (hlim : ∀ i y, Tendsto (fun k => (b k i).val.val (q k y)) atTop (𝓝 (v i y)))
    {w : Space N} (hact : ∀ i y,
      Tendsto (fun k => (L k (b k (some i))).val.val (q k y)) atTop
        (𝓝 (w i * v (some i) y))) :
    ∀ i j, Tendsto (fun k => nonconstantBlock (U := ↥V) (L k) (b k) i j) atTop
      (𝓝 (if i = j then w i else 0)) := by
  intro i j
  let C := fun k t => (b k).repr (L k (b k (some j))) t
  let a := fun t : Option (Fin N) => if t = some j then w j else 0
  let u := fun k t => (b k t).val.val
  have hc (y : Y) : Tendsto (fun k => ∑ t, C k t * u k t (q k y)) atTop
      (𝓝 (∑ t, a t * v t y)) := by
    rw [show ∑ t, a t * v t y = w j * v (some j) y by simp [a,ite_mul]]
    refine (hact j y).congr' (Eventually.of_forall fun k => ?_)
    let ev : V →ₗ[ℂ] ℂ :=
      (LinearMap.proj (q k y)).comp ((holomorphicAlgebra n (X := X)).val.toLinearMap.comp
        V.subtype)
    have he := congrArg ev ((b k).sum_repr (L k (b k (some j))))
    simp only [map_sum,map_smul,smul_eq_mul] at he
    exact he.symm
  have hh := coefficient_limit (u := u) (q := q) hv hlim hc (some i)
  by_cases hij : i = j
  · subst i
    simpa [a,C,nonconstantBlock,LinearMap.toMatrix_apply] using hh
  · simpa [a,C,nonconstantBlock,LinearMap.toMatrix_apply,hij] using hh

private theorem chart_of_eventual_stability [FiniteDimensional ℂ V]
    (hf : AffineEmbedding n f) (hs : withConstants f = V)
    (hg : ∀ u ∈ V, u.val ∈ O n p d)
    (b : ℕ → Basis (Option (Fin N)) ℂ V) (hb : ∀ k, (b k none).val = 1)
    (L : ℕ → Module.End ℂ V) (ht : ∀ x, ∀ᶠ k in atTop, AgreesAt (V := V) (L k) x)
    (hstable : ∀ᶠ k in atTop, strictlyStableRows (nonconstantBlock (U := ↥V) (L k) (b k))) :
    PolynomialChart n p d := by
  obtain ⟨s,_,h⟩ := finite_uniformization_test (V := V) hf hs hg
  have hlocal : ∀ᶠ k in atTop, ∀ x ∈ s, AgreesAt (V := V) (L k) x :=
    (eventually_all_finset (p := fun x k => AgreesAt (V := V) (L k) x) s).mpr (fun x _ => ht x)
  have done : ∀ᶠ _k : ℕ in atTop, PolynomialChart n p d := by
    filter_upwards [hlocal,hstable] with k hu hv
    exact h N (b k) (hb k) (L k) hu hv
  exact done.exists.choose_spec

/-- It is enough to find operators on a fixed space of growth functions
whose restrictions to any fixed point are eventually tangent and whose
limits on a moving basis are the inward radial action. -/
theorem chart_of_radial_limit [FiniteDimensional ℂ V] {Y : Type*}
    (hf : AffineEmbedding n f) (hs : withConstants f = V)
    (hg : ∀ u ∈ V, u.val ∈ O n p d)
    (b : ℕ → Basis (Option (Fin N)) ℂ V) (hb : ∀ k, (b k none).val = 1)
    (L : ℕ → Module.End ℂ V) (ht : ∀ x, ∀ᶠ k in atTop, AgreesAt (V := V) (L k) x)
    (q : ℕ → Y → X) {v : Option (Fin N) → Y → ℂ} (hv : LinearIndependent ℂ v)
    (hlim : ∀ i y, Tendsto (fun k => (b k i).val.val (q k y)) atTop (𝓝 (v i y)))
    {w : Space N} (hw : ∀ i, (w i).re < 0)
    (hact : ∀ i y, Tendsto (fun k => (L k (b k (some i))).val.val (q k y)) atTop
        (𝓝 (w i * v (some i) y))) :
    PolynomialChart n p d := by
  apply chart_of_eventual_stability (V := V) hf hs hg b hb L ht
  apply eventually_strictlyStableRows
    (B := fun k => nonconstantBlock (U := ↥V) (L k) (b k)) hw
  exact block_limit (V := V) (w := w) b L q hv hlim hact

end LiuUniformization
