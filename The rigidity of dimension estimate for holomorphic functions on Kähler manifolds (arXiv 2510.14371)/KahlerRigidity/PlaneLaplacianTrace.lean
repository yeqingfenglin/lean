import KahlerRigidity.PlaneLaplacianEigen
import PoincareLib.Geometry.Riemannian.Tensor.LaplacianTrace
import PoincareLib.Geometry.Riemannian.ScalarOperators.Scaling

/-!
# Tracing the Hermitian Hessian commutator

We contract in any orthonormal eigenbasis. Each congruent pair of
directions contributes twice, canceling the factor of two in the trace
of the real Hermitian Hessian.
-/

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

theorem planeTensor_trace (hf : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f) (x : X) :
    ∑ i, K.planeTensor f x ![g.orthonormalBasis x i,g.orthonormalBasis x i] =
      2 * D.laplacian f x := by
  simp only [planeTensor,planeForm,Matrix.cons_val_zero,Matrix.cons_val_one,
    Finset.sum_add_distrib,← K.laplacian_eq_sum_rotated (hf x),two_mul]
  rfl

/-- Trace in the derivative slots. -/
theorem planeDD_first (hf : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f) (x : X) (u v : T x) :
    letI : Bundle.RiemannianBundle (TangentSpace I₀ : X → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ b : OrthonormalBasis (Fin (Module.finrank ℝ (T x))) ℝ (T x),
      ∑ i, K.planeDD f x (b i) (b i) u v =
        D.tensorLaplacian (K.planeTensor f) x ![u,v] := by
  let : Bundle.RiemannianBundle (TangentSpace I₀ : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro b
  obtain ⟨A,hA⟩ := (D.covariantTensorDerivative_isSmooth (K.planeD_smooth hf)).1 x
  let B := bilinearOfTensorCons A ![u,v]
  have he (w : T x) : K.planeDD f x w w u v = B w w := hA _
  simp_rw [he]
  exact (bilinear_sum_orthonormalBasis_eq B b (g.orthonormalBasis x)).trans
    (Finset.sum_congr rfl fun i _ => (he (g.orthonormalBasis x i)).symm)

/-- Trace in the Hessian slots. -/
theorem planeDD_last (hf : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f) (x : X) (u v : T x) :
    letI : Bundle.RiemannianBundle (TangentSpace I₀ : X → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ b : OrthonormalBasis (Fin (Module.finrank ℝ (T x))) ℝ (T x),
      ∑ i, K.planeDD f x u v (b i) (b i) = 2 * D.hessian (D.laplacian f) x u v := by
  let : Bundle.RiemannianBundle (TangentSpace I₀ : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro b
  obtain ⟨A,hA⟩ := (D.covariantTensorDerivative_isSmooth (K.planeD_smooth hf)).1 x
  let B := bilinearOfTwoTensor ((A.curryLeft u).curryLeft v)
  have he (w : T x) : K.planeDD f x u v w w = B w w := hA _
  have hs := D.sum_secondCovariantTensorDerivative_eq_hessian_trace
    (K.planeTensor_smooth hf) (K.planeD_smooth hf) x u v
  rw [show (fun y => ∑ i, K.planeTensor f y
      ![g.orthonormalBasis y i,g.orthonormalBasis y i]) =
      fun y => 2 * D.laplacian f y from funext (K.planeTensor_trace hf),
    D.hessian_const_mul] at hs
  rw [← hs]
  simp_rw [he]
  exact (bilinear_sum_orthonormalBasis_eq B b (g.orthonormalBasis x)).trans
    (Finset.sum_congr rfl fun i _ => (he (g.orthonormalBasis x i)).symm)

/-- The full diagonal Lichnerowicz formula at an eigenvector. -/
theorem planeTensor_laplacian (hf : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f)
    {x : X} {v : T x} {c : ℝ} (hv : K.PlaneEigen f x v c) :
    letI : Bundle.RiemannianBundle (TangentSpace I₀ : X → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ (b : OrthonormalBasis (Fin (Module.finrank ℝ (T x))) ℝ (T x))
      (d : Fin (Module.finrank ℝ (T x)) → ℝ), (∀ i, K.PlaneEigen f x (b i) (d i)) →
      D.tensorLaplacian (K.planeTensor f) x ![v,v] =
        K.planeTrace (D.laplacian f) x v +
        ∑ i, (c - d i) * D.curvatureTensor x (b i) (K.J x (b i)) v (K.J x v) := by
  let : Bundle.RiemannianBundle (TangentSpace I₀ : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro b d hd
  obtain ⟨e,he⟩ := K.plane_rotated_basis x b
  have h := Finset.sum_congr (rfl : Finset.univ = Finset.univ)
    (fun i _ => K.planeDD_exchange hf (hd i) hv)
  have hJ := K.planeDD_first hf x v v e
  simp_rw [he] at hJ
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,K.planeDD_first hf x v v b,hJ,
    K.planeDD_last hf x v v b,K.planeDD_last hf x (K.J x v) (K.J x v) b] at h
  unfold planeTrace
  linarith only [h]

theorem planeTensor_laplacian_le (hb : K.NonnegativeBisectional)
    (hf : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f) {x : X} {v : T x} {c : ℝ}
    (hv : K.planeTrace f x v = c * g.inner x v v)
    (hmin : ∀ w, c * g.inner x w w ≤ K.planeTrace f x w) :
    D.tensorLaplacian (K.planeTensor f) x ![v,v] ≤ K.planeTrace (D.laplacian f) x v := by
  let : Bundle.RiemannianBundle (TangentSpace I₀ : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨b,d,hd⟩ := K.plane_eigenbasis hf x
  rw [K.planeTensor_laplacian hf (K.planeEigen_of_min hf hv hmin) b d hd]
  refine add_le_of_nonpos_right (Finset.sum_nonpos fun i _ => ?_)
  have hi : g.inner x (b i) (b i) = 1 := by
    change inner ℝ (b i) (b i) = 1
    rw [real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,one_pow]
  exact mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (K.planeEigen_le (hd i) hi hmin)) (hb x _ _)

end KahlerRigidity.Liu.ParallelComplexStructure
