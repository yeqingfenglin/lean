import KahlerRigidity.PlaneLaplacianExchange
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Diagonalizing the Hermitian Hessian on the real tangent space -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {n : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "T" => TangentSpace (𝓡 n)
local notation "I₀" => 𝓡 n

variable {f : X → ℝ}

/-- Raising one index of the Hermitian Hessian. -/
def planeOperator (f : X → ℝ) (x : X) : T x →L[ℝ] T x :=
  let A := D.connection (D.gradient f) x
  A - (K.J x).comp (A.comp (K.J x))

theorem planeOperator_inner (hf : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f)
    (x : X) (u v : T x) :
    g.inner x (K.planeOperator f x u) v = K.planeForm f x u v := by
  simp only [planeOperator,planeForm,D.hessian_eq_inner_connection_gradient (hf x),
    sub_apply,ContinuousLinearMap.comp_apply,map_sub,K.skew,sub_neg_eq_add]

open private vanishing_linear_coeff from KahlerRigidity.ContactBianchiNull

theorem planeEigen_of_min (hf : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f) {x : X} {u : T x}
    {c : ℝ} (hu : K.planeTrace f x u = c * g.inner x u u)
    (hmin : ∀ v, c * g.inner x v v ≤ K.planeTrace f x v) :
    K.PlaneEigen f x u c := by
  intro v
  let A := K.planeOperator f x
  have h (w : T x) : K.planeTrace f x w = g.inner x (A w) w :=
    (K.planeOperator_inner hf x w w).symm
  have hs : g.inner x (A v) u = g.inner x (A u) v := by
    unfold A
    rw [K.planeOperator_inner hf,K.planeForm_symm hf,K.planeOperator_inner hf]
  rw [h] at hu
  suffices hh : 2*(g.inner x (A u) v - c * g.inner x u v) = 0 by
    rw [← K.planeOperator_inner hf]
    unfold A at hh
    linarith only [hh]
  apply vanishing_linear_coeff (b := g.inner x (A v) v - c*g.inner x v v)
  intro t
  have ht := hmin (t • u + v)
  rw [h] at ht
  simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,hs,hu,g.symm x v u] at ht
  linarith only [ht]

theorem planeEigen_le {x : X} {u : T x}
    {c d : ℝ} (hu : K.PlaneEigen f x u d) (hu' : g.inner x u u = 1)
    (hmin : ∀ v, c * g.inner x v v ≤ K.planeTrace f x v) :
    c ≤ d := by
  have h : c * g.inner x u u ≤ K.planeForm f x u u := hmin u
  rwa [hu _,hu',mul_one,mul_one] at h

theorem plane_eigenbasis (hf : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f) (x : X) :
    letI : Bundle.RiemannianBundle (TangentSpace I₀ : X → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ (T x))) ℝ (T x))
      (c : Fin (Module.finrank ℝ (T x)) → ℝ), ∀ i, K.PlaneEigen f x (b i) (c i) := by
  let : Bundle.RiemannianBundle (TangentSpace I₀ : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let _ : FiniteDimensional ℝ (T x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  let A := (K.planeOperator f x).toLinearMap
  have h : A.IsSymmetric := by
    intro v w
    change g.inner x (K.planeOperator f x v) w = g.inner x v (K.planeOperator f x w)
    rw [g.symm x v,K.planeOperator_inner hf,K.planeOperator_inner hf,K.planeForm_symm hf]
  let b := h.eigenvectorBasis rfl
  let c := h.eigenvalues rfl
  refine ⟨b,c,fun i v => ?_⟩
  have he : K.planeOperator f x (b i) = c i • b i := h.apply_eigenvectorBasis rfl i
  rw [← K.planeOperator_inner hf,he,map_smul,smul_apply,smul_eq_mul]

theorem plane_rotated_basis (x : X) :
    letI : Bundle.RiemannianBundle (TangentSpace I₀ : X → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ b : OrthonormalBasis (Fin (Module.finrank ℝ (T x))) ℝ (T x),
    ∃ e : OrthonormalBasis (Fin (Module.finrank ℝ (T x))) ℝ (T x),
      ∀ i, e i = K.J x (b i) := by
  let : Bundle.RiemannianBundle (TangentSpace I₀ : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro b
  let L : T x ≃ₗ[ℝ] T x :=
    { (K.J x).toLinearMap with
      invFun := fun w => -(K.J x w)
      left_inv := fun w => by simp [K.sq]
      right_inv := fun w => by simp [K.sq] }
  let c := b.toBasis.map L
  have hc : Orthonormal ℝ c := by
    apply orthonormal_iff_ite.mpr
    intro i j
    change g.inner x (K.J x (b i)) (K.J x (b j)) = _
    rw [K.isometry]
    exact b.inner_eq_ite i j
  exact ⟨c.toOrthonormalBasis hc,fun i => by simp [c,L]⟩

end KahlerRigidity.Liu.ParallelComplexStructure
