/-
Copyright (c) 2026 The PoincareLib contributors.
The rotated trace calculation adapts PoincareConjecture 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/Comparison/Volume/Transverse/CurvatureTrace.lean,
to an orthogonal complex structure acting on a single tangent space.
-/
import KahlerRigidity.LiuPluriharmonic
import PoincareLib.Geometry.Riemannian.Curvature.SectionalBounds
import PoincareLib.Geometry.Riemannian.Normalization.Curvature.Tensorial
import PoincareLib.Geometry.Riemannian.Tensor.Contraction

/-!
# From holomorphic bisectional curvature to Ricci and sectional curvature

PoincareLib uses the convention R(a,b,c,d) = ⟨R(a,b)d,c⟩. Parallelism of J
implies that curvature commutes with J. The first Bianchi identity then
expresses R(u,Ju,v,Jv) as a sum of two real sectional numerators. Tracing
over an orthonormal basis gives twice the real Ricci quadratic form.
-/

noncomputable section
set_option autoImplicit false

open PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {n : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

/-- Nonnegative holomorphic bisectional curvature, without normalization
of the two vectors. The sign is invariant under positive rescaling. -/
def NonnegativeBisectional : Prop :=
  ∀ x (u v : TangentSpace (𝓡 n) x), 0 ≤ D.curvatureTensor x u (K.J x u) v (K.J x v)

private theorem second_derivative_J {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U)
    {V W : Vec n X} (hV : VecSmooth U V) (hW : VecSmooth U W)
    (a : TangentSpace (𝓡 n) x) :
    D.connection (fun y => D.connection (fun z => K.J z (W z)) y (V y)) x a =
      K.J x (D.connection (fun y => D.connection W y (V y)) x a) := by
  have hVx := hV.contMDiffAt (hU.mem_nhds hx)
  have hWx := hW.contMDiffAt (hU.mem_nhds hx)
  have h₁ := D.contMDiffAt_covariantDerivativeOnFields hVx (K.smooth W x hWx)
  have h₂ := D.contMDiffAt_covariantDerivativeOnFields hVx hWx
  have heq : D.connection (fun y => D.connection (fun z => K.J z (W z)) y (V y)) x =
      D.connection (fun y => K.J y (D.connection W y (V y))) x := by
    apply D.connection.isCovariantDerivativeOn.congr_of_eqOn
      (h₁.mdifferentiableAt (by simp))
      ((K.smooth _ x h₂).mdifferentiableAt (by simp)) (hU.mem_nhds hx)
    intro y hy
    exact K.parallel W y (hW.contMDiffAt (hU.mem_nhds hy)) _
  rw [heq]
  exact K.parallel _ x h₂ a

/-- Curvature of a connection preserving J is complex linear in its
vector argument. The local extensions need not themselves respect J. -/
theorem curvature_J (x : X) (u v w : TangentSpace (𝓡 n) x) :
    D.curvature x u v (K.J x w) = K.J x (D.curvature x u v w) := by
  let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x
  let E := fun a : TangentSpace (𝓡 n) x => FiberBundle.extend (EuclideanSpace ℝ (Fin n)) a
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ x
  have hE (a : TangentSpace (𝓡 n) x) : VecSmooth e.baseSet (E a) :=
    contMDiffOn_extend_baseSet x a
  have hJ : VecSmooth e.baseSet (fun y => K.J y (E w y)) := by
    intro y hy
    exact (K.smooth _ y ((hE w).contMDiffAt (e.open_baseSet.mem_nhds hy))).contMDiffWithinAt
  have he := D.curvatureOnFields_third_eq_of_eq_at e.open_baseSet hx (E u) (E v)
    (E (K.J x w)) _ (hE u) (hE v) (hE _) hJ (by simp [E])
  change D.curvatureOnFields (E u) (E v) (E (K.J x w)) x =
    K.J x (D.curvatureOnFields (E u) (E v) (E w) x)
  rw [he]
  unfold curvatureOnFields
  rw [K.second_derivative_J e.open_baseSet hx (hE v) (hE w),
    K.second_derivative_J e.open_baseSet hx (hE u) (hE w),
    K.parallel _ x ((hE w).contMDiffAt (e.open_baseSet.mem_nhds hx))]
  simp only [map_sub]

private theorem bianchi (D : LeviCivitaData g) (x : X) (u v w : TangentSpace (𝓡 n) x) :
    D.curvature x u v w + D.curvature x v w u + D.curvature x w u v = 0 := by
  let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x
  exact D.curvatureOnFields_bianchi e.open_baseSet _ _ _
    (contMDiffOn_extend_baseSet x u) (contMDiffOn_extend_baseSet x v)
    (contMDiffOn_extend_baseSet x w) (FiberBundle.mem_baseSet_trivializationAt _ _ x)

private theorem swap_pair (D : LeviCivitaData g) (x : X) (u v : TangentSpace (𝓡 n) x) :
    D.curvatureTensor x v u v u = D.curvatureTensor x u v u v := by
  rw [D.curvatureTensor_swap_first, D.curvatureTensor_swap_last, neg_neg]

/-- Bisectional curvature in terms of two unnormalized real sectional curvatures. -/
theorem bisectional_eq_sum (x : X) (u v : TangentSpace (𝓡 n) x) :
    D.curvatureTensor x u (K.J x u) v (K.J x v) =
      D.curvatureTensor x u v u v + D.curvatureTensor x (K.J x u) v (K.J x u) v := by
  have h := congrArg (fun z => g.inner x z (K.J x v)) (bianchi D x u (K.J x u) v)
  simp only [map_add, add_apply, map_zero, zero_apply, K.curvature_J, K.isometry] at h
  have h₁ := D.curvatureTensor_swap_last x u (K.J x u) (K.J x v) v
  have h₂ := D.curvatureTensor_swap_last x (K.J x u) v (K.J x u) v
  have h₃ := K.skew x (D.curvature x (K.J x u) v u) v
  rw [← K.curvature_J] at h₃
  have h₄ := swap_pair D x u v
  unfold curvatureTensor at h₁ h₂ h₄ ⊢
  linarith only [h, h₁, h₂, h₃, h₄]

/-- The rotated orthonormal basis has the same contraction. -/
private theorem ricci_rotated (x : X) (v : TangentSpace (𝓡 n) x) :
    (∑ i, D.curvatureTensor x (g.orthonormalBasis x i) v (g.orthonormalBasis x i) v) =
      ∑ i, D.curvatureTensor x (K.J x (g.orthonormalBasis x i)) v
        (K.J x (g.orthonormalBasis x i)) v := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  let e : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) x :=
    { (K.J x).toLinearMap with
      invFun := fun w => -(K.J x w)
      left_inv := fun w => by simp [K.sq]
      right_inv := fun w => by simp [K.sq] }
  let c := b.toBasis.map e
  have hc : Orthonormal ℝ c := by
    apply orthonormal_iff_ite.mpr
    intro i j
    change g.inner x (K.J x (b i)) (K.J x (b j)) = _
    rw [K.isometry]
    exact b.inner_eq_ite i j
  let d := c.toOrthonormalBasis hc
  have hd (i) : d i = K.J x (b i) := by simp [d, c, e]
  have h := bilinear_sum_orthonormalBasis_eq (D.curvatureTensor_bilinear_first_third x v v) b d
  simpa only [curvatureTensor_bilinear_first_third_apply, hd] using h

/-- Taking the trace in the real tangent space counts each complex direction twice. -/
theorem twice_ricci (x : X) (v : TangentSpace (𝓡 n) x) :
    2 * D.ricci x v v = ∑ i, D.curvatureTensor x (g.orthonormalBasis x i)
      (K.J x (g.orthonormalBasis x i)) v (K.J x v) := by
  have h : D.ricci x v v =
      ∑ i, D.curvatureTensor x (g.orthonormalBasis x i) v (g.orthonormalBasis x i) v :=
    Finset.sum_congr rfl fun i _ => swap_pair D x _ _
  simp_rw [K.bisectional_eq_sum x _ v]
  rw [Finset.sum_add_distrib, ← K.ricci_rotated, ← h, two_mul]

/-- Nonnegative bisectional curvature implies the Ricci hypothesis in Cheng–Yau. -/
theorem ricci_nonneg (h : K.NonnegativeBisectional) (x : X) (v : TangentSpace (𝓡 n) x) :
    0 ≤ D.ricci x v v := by
  have hsum : 0 ≤ 2 * D.ricci x v v := by
    rw [K.twice_ricci]
    exact Finset.sum_nonneg fun i _ => h x _ _
  linarith

/-- The Jacobi curvature numerator of the complex line through u. -/
theorem holomorphic_section_nonneg (h : K.NonnegativeBisectional)
    (x : X) (u : TangentSpace (𝓡 n) x) :
    0 ≤ g.inner x (D.curvature x (K.J x u) u u) (K.J x u) := by
  have h' := h x u u
  rw [K.bisectional_eq_sum, D.curvatureTensor_zero_first, zero_add] at h'
  exact h'

/-- The sign also holds for the sectional quotient, including its totalized
value when the vector vanishes. -/
theorem sectional_nonneg (h : K.NonnegativeBisectional) (x : X)
    (u : TangentSpace (𝓡 n) x) : 0 ≤ D.sectionalCurvature x u (K.J x u) := by
  have hperp : g.inner x u (K.J x u) = 0 := by
    have hs := K.skew x u u
    rw [g.symm x (K.J x u)] at hs
    linarith
  unfold sectionalCurvature
  rw [hperp, K.isometry, zero_pow (by decide : 2 ≠ 0), sub_zero]
  exact div_nonneg (h x u u) (mul_self_nonneg _)

end KahlerRigidity.Liu.ParallelComplexStructure
