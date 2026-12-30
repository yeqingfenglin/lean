import KahlerRigidity.ContactBianchi
import KahlerRigidity.RadialContact
import PoincareLib.Geometry.Riemannian.Hessian.Derivative
import PoincareLib.Geometry.Riemannian.Hessian.Commutation

/-!
# The real Hermitian Hessian and its Codazzi identity

The real form is twice the Hermitian part of the Hessian. Its first
derivatives satisfy the closedness identity of the corresponding
two-form. We prove it from the scalar commutator and first Bianchi
identity, working entirely with the Levi-Civita connection.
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

/-- Polarization of the trace on a complex line. -/
def planeForm (f : X → ℝ) (x : X) (u v : T x) : ℝ :=
  D.hessian f x u v + D.hessian f x (K.J x u) (K.J x v)

def planeTensor (f : X → ℝ) : CovariantTensorEvaluation n X 2 :=
  fun x v => K.planeForm f x (v 0) (v 1)

def planeD (f : X → ℝ) (x : X) (a u v : T x) : ℝ :=
  D.covariantTensorDerivative (K.planeTensor f) x ![a,u,v]

def planeDD (f : X → ℝ) (x : X) (b a u v : T x) : ℝ :=
  D.covariantTensorDerivative (D.covariantTensorDerivative (K.planeTensor f))
    x ![b,a,u,v]

theorem planeForm_symm (hf : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f) (x : X) (u v : T x) :
    K.planeForm f x u v = K.planeForm f x v u := by
  rw [planeForm,planeForm,D.hessian_symm hf x u v,D.hessian_symm hf x (K.J x u)]

theorem planeForm_rotate (hf : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f) (x : X) (u v : T x) :
    K.planeForm f x (K.J x u) (K.J x v) = K.planeForm f x u v := by
  simp only [planeForm,K.sq,D.hessian_eq_inner_connection_gradient (hf x),
    map_neg,neg_apply,neg_neg,add_comm]

theorem planeTensor_smooth (hf : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f) :
    IsSmoothCovariantTensor (K.planeTensor f) := by
  have h := D.hessian_isSmoothCovariantTensor hf
  constructor
  · intro x
    obtain ⟨A,hA⟩ := h.1 x
    refine ⟨A + A.compLinearMap (fun _ => (K.J x).toLinearMap),fun v => ?_⟩
    exact congrArg₂ (· + ·) (hA v) (hA (fun i => K.J x (v i)))
  · intro U hU V hV
    exact (h.2 U hU V hV).add (h.2 U hU (fun i y => K.J y (V i y))
      (fun i y hy => (K.smooth (V i) y
        ((hV i).contMDiffAt (hU.mem_nhds hy))).contMDiffWithinAt))

theorem planeD_smooth (hf : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f) :
    IsSmoothCovariantTensor (D.covariantTensorDerivative (K.planeTensor f)) :=
  D.covariantTensorDerivative_isSmooth (K.planeTensor_smooth hf)

private theorem normal_pair {P : CovariantTensorEvaluation n X 2}
    (hP : IsSmoothCovariantTensor P) {x : X} (U V : NormalExtension D x) :
    ContMDiffAt I₀ 𝓘(ℝ,ℝ) ∞ (fun y => P y ![U.f y,V.f y]) x ∧
    ∀ a, D.covariantTensorDerivative P x ![a,U.f x,V.f x] =
      mvfderiv I₀ (fun y => P y ![U.f y,V.f y]) x a := by
  let W : Fin 2 → NormalExtension D x := ![U,V]
  have he (y : X) : (fun i => (W i).f y) = ![U.f y,V.f y] := by
    funext i
    fin_cases i <;> rfl
  constructor
  · simpa only [he] using hP.contMDiffAt_apply (X := fun i => (W i).f)
      (x := x) (fun i => (W i).smooth)
  · intro a
    simpa only [he,Matrix.Fin.cons_vecCons] using normal_tensor_derivative D hP x a
      (fun i => (W i).f) (fun i => (W i).smooth) (fun i => (W i).flat a)

private def hessD (D : LeviCivitaData g) (f : X → ℝ) (x : X) (a u v : T x) : ℝ :=
  D.covariantTensorDerivative (fun y w => D.hessian f y (w 0) (w 1)) x ![a,u,v]

private theorem planeD_eq (hf : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f) (x : X) (a u v : T x) :
    K.planeD f x a u v = hessD D f x a u v + hessD D f x a (K.J x u) (K.J x v) := by
  obtain ⟨U,rfl⟩ := normal_extension D x u
  obtain ⟨V,rfl⟩ := normal_extension D x v
  have h := normal_pair (D.hessian_isSmoothCovariantTensor hf) U V
  have h' := normal_pair (D.hessian_isSmoothCovariantTensor hf) (K.normalJ U) (K.normalJ V)
  have he := (normal_pair (K.planeTensor_smooth hf) U V).2 a
  exact he.trans ((congrArg (fun L => L a)
    (mvfderiv_add (h.1.mdifferentiableAt (by simp)) (h'.1.mdifferentiableAt (by simp)))).trans
      (congrArg₂ (· + ·) (h.2 a).symm (h'.2 a).symm))

open private bianchi from KahlerRigidity.LiuRicci

private theorem bianchi_plane (x : X) (a b : T x) :
    D.curvature x (K.J x b) b (K.J x a) +
      D.curvature x a (K.J x b) (K.J x b) + D.curvature x a b b = 0 := by
  have h : D.curvature x b (K.J x a) (K.J x b) =
      D.curvature x a (K.J x b) (K.J x b) := by
    apply (g.inner_isInvertible x).injective
    ext w
    exact K.swap_J_first x b a w (K.J x b)
  have h' := bianchi D x (K.J x b) b (K.J x a)
  rwa [h,K.contact_curvature_rotate] at h'

private theorem hessD_neg (D : LeviCivitaData g) (hf : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f)
    (x : X) (a u v : T x) : hessD D f x a u (-v) = -hessD D f x a u v := by
  obtain ⟨A,hA⟩ := (D.covariantTensorDerivative_isSmooth
    (D.hessian_isSmoothCovariantTensor hf)).1 x
  unfold hessD
  rw [hA,hA]
  let L := A.toLinearMap ![a,u,0] 2
  have he (w : T x) : L w = A ![a,u,w] := by
    apply congrArg A
    funext i
    fin_cases i <;> rfl
  rw [← he,← he,map_neg]

theorem planeD_symm (hf : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f) (x : X) (a u v : T x) :
    K.planeD f x a u v = K.planeD f x a v u := by
  have hs (v w : T x) : hessD D f x a v w = hessD D f x a w v :=
    D.covariantTensorDerivative_hessian_symm hf x a v w
  rw [K.planeD_eq hf,K.planeD_eq hf,hs u v,hs (K.J x u) (K.J x v)]

/-- Closedness written for a single complex line in the last two slots. -/
theorem plane_codazzi (hf : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f) (x : X) (a b : T x) :
    K.planeD f x a b b =
      K.planeD f x b a b + K.planeD f x (K.J x b) a (K.J x b) := by
  have hc (u v w : T x) : hessD D f x u v w - hessD D f x v u w =
      -mvfderiv I₀ f x (D.curvature x u v w) :=
    D.covariantTensorDerivative_hessian_commutator hf x u v w
  have hs (u v w : T x) : hessD D f x u v w = hessD D f x u w v :=
    D.covariantTensorDerivative_hessian_symm hf x u v w
  have ht := congrArg (mvfderiv I₀ f x) (K.bianchi_plane x a b)
  rw [map_add,map_add,map_zero] at ht
  rw [K.planeD_eq hf,K.planeD_eq hf,K.planeD_eq hf,K.sq,hessD_neg D hf]
  linarith only [ht,hc a b b,hc a (K.J x b) (K.J x b),
    hc (K.J x b) b (K.J x a),hs b (K.J x a) (K.J x b),hs (K.J x b) (K.J x a) b]

end KahlerRigidity.Liu.ParallelComplexStructure
