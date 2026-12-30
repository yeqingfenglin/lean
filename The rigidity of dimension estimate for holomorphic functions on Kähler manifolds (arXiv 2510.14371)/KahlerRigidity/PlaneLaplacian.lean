import KahlerRigidity.PlaneLaplacianTrace
import PoincareLib.Geometry.Riemannian.Tensor.MaximumPrinciple.Contact

/-!
# A scalar Laplacian inequality at the lowest Hermitian eigenvalue

The testing field has vanishing first and diagonal second covariant
derivatives at the center. Its squared length has zero Laplacian
there, and the tensor Laplacian reduces to a scalar one.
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

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The fields used to test tensor inequalities exist at each point
in every prescribed direction. -/
theorem plane_normal_field (D : LeviCivitaData g) (x : X) (v : T x) :
    ∃ V : (y : X) → T y, V x = v ∧
      (∀ᶠ y in 𝓝 x, ContMDiffAt I₀ ((I₀).prod I₀) ∞ (T% V) y) ∧
      (∀ a, D.connection V x a = 0) ∧
      ∀ a, D.connection
        (D.covariantDerivativeOnFields (FiberBundle.extend E a) V) x a = 0 := by
  obtain ⟨_,Y,_,_,hY,hy,_,hd,he⟩ := D.exists_radialParallelField x v
  refine ⟨fieldFromCenteredCoordinates x Y,hy,?_,hd,he⟩
  filter_upwards [(isOpen_extChartAt_source (I := I₀) x).mem_nhds (mem_extChartAt_source x)]
    with y hy
  exact contMDiffAt_fieldFromCenteredCoordinates x hY.contDiffAt hy

def planeMetric (g : RiemannianMetric n X) : CovariantTensorEvaluation n X 2 :=
  fun x v => g.inner x (v 0) (v 1)

theorem planeMetric_smooth (g : RiemannianMetric n X) :
    IsSmoothCovariantTensor (planeMetric g) := by
  constructor
  · intro x
    let A : MultilinearMap ℝ (fun _ : Fin 2 => T x) ℝ :=
      { toFun := fun v => g.inner x (v 0) (v 1)
        map_update_add' := by intro _ v i a b; fin_cases i <;> simp [map_add]
        map_update_smul' := by intro _ v i c a; fin_cases i <;> simp }
    exact ⟨A,fun _ => rfl⟩
  · intro U hU W hW
    have h := (g.contMDiff.contMDiffOn.clm_bundle_apply (hW 0)).clm_bundle_apply (hW 1)
    intro y hy
    have hs := (Bundle.contMDiffAt_totalSpace.mp ((h y hy).contMDiffAt (hU.mem_nhds hy))).2
    simpa [planeMetric] using hs.contMDiffWithinAt

theorem planeMetric_parallel (D : LeviCivitaData g) :
    D.covariantTensorDerivative (planeMetric g) = 0 := by
  funext x v
  have hv : v = ![v 0,v 1,v 2] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  exact D.covariantTensorDerivative_metric_eq_zero x _ _ _

theorem planeMetric_laplacian (D : LeviCivitaData g) (x : X) (v w : T x) :
    D.tensorLaplacian (planeMetric g) x ![v,w] = 0 := by
  change (∑ i, D.covariantTensorDerivative (D.covariantTensorDerivative (planeMetric g))
    x ![g.orthonormalBasis x i,g.orthonormalBasis x i,v,w]) = 0
  rw [planeMetric_parallel]
  simp [covariantTensorDerivative,mvfderiv_const]

theorem plane_normal_length (D : LeviCivitaData g) (x : X) (V : (y : X) → T y)
    (hV : ContMDiffAt I₀ ((I₀).prod I₀) ∞ (T% V) x)
    (hfirst : ∀ a, D.connection V x a = 0)
    (hsecond : ∀ a, D.connection
      (D.covariantDerivativeOnFields (FiberBundle.extend E a) V) x a = 0) :
    D.laplacian (fun y => g.inner y (V y) (V y)) x = 0 := by
  have h := D.tensorLaplacian_eq_laplacian_of_zero_jets (planeMetric_smooth g)
    (fun _ => V) x (fun _ => hV) (fun _ => hfirst) (fun _ => hsecond)
  have hv : (fun _ : Fin 2 => V x) = ![V x,V x] := by
    funext i
    fin_cases i <;> rfl
  rw [hv] at h
  exact h.symm.trans (planeMetric_laplacian D x (V x) (V x))

theorem planeTrace_laplacian_le (hb : K.NonnegativeBisectional)
    (hf : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f) (x : X) (V : (y : X) → T y)
    (hV : ContMDiffAt I₀ ((I₀).prod I₀) ∞ (T% V) x)
    (hfirst : ∀ a, D.connection V x a = 0)
    (hsecond : ∀ a, D.connection
      (D.covariantDerivativeOnFields (FiberBundle.extend E a) V) x a = 0)
    {c : ℝ} (hc : K.planeTrace f x (V x) = c * g.inner x (V x) (V x))
    (hmin : ∀ w, c * g.inner x w w ≤ K.planeTrace f x w) :
    D.laplacian (fun y => K.planeTrace f y (V y)) x ≤
      K.planeTrace (D.laplacian f) x (V x) := by
  have h := D.tensorLaplacian_eq_laplacian_of_zero_jets (K.planeTensor_smooth hf)
    (fun _ => V) x (fun _ => hV) (fun _ => hfirst) (fun _ => hsecond)
  have hv : (fun _ : Fin 2 => V x) = ![V x,V x] := by
    funext i
    fin_cases i <;> rfl
  rw [hv] at h
  exact h.symm.trans_le (K.planeTensor_laplacian_le hb hf hc hmin)

end KahlerRigidity.Liu.ParallelComplexStructure
