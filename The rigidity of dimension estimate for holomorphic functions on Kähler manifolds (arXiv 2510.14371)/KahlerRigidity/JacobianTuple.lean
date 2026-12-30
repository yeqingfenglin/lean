import KahlerRigidity.JacobianPlane
import KahlerRigidity.UniformWeightRank
import KahlerRigidity.ContactBianchiNormal

/-!
# The real frame of a holomorphic tuple
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle
namespace KahlerRigidity.Liu.ParallelComplexStructure.Jacobian

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 m) y
local notation "IT" => ((𝓡 m).prod (𝓡 m))
local notation "TX" => TangentSpace (𝓡 m)

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
variable {n : ℕ} {x : X} (K : ParallelComplexStructure D)
open scoped Matrix.Norms.Operator Matrix
local notation "E" => (Fin n → ℂ)
local notation "Idx" => (Fin n ⊕ Fin n)
variable {F : X → (Fin n → ℂ)}
open UniformWeight

def parts (F : X → E) : Idx → X → ℝ :=
  Sum.elim (fun i y => (F y i).re) (fun i y => (F y i).im)

def frame (D : LeviCivitaData g) (F : X → E) : Idx → TM :=
  fun i => D.gradient (parts F i)

def jacSq (D : LeviCivitaData g) (F : X → E) (x : X) : ℝ :=
  (gram g (frame D F) x).det

theorem parts_smooth (hf : HolomorphicTuple K F) (i : Idx) : ContMDiff Iᵣ R ∞ (parts F i) := by
  rcases i with i | i
  · exact (smooth_parts (hf i).1).1
  · exact (smooth_parts (hf i).1).2

theorem parts_trace (hf : HolomorphicTuple K F) (i : Idx) (x : X) (v : TX x) :
    K.planeTrace (parts F i) x v = 0 := by
  have h (j : Fin n) := K.hessian_pair (smooth_parts (hf j).1).1
    (smooth_parts (hf j).1).2 (K.isCR_of_mvfderiv (hf j).1 (hf j).2) x v
  rcases i with i | i
  · exact (h i).1
  · exact (h i).2

theorem frame_smooth (hf : HolomorphicTuple K F) (x : X) (i : Idx) :
    SmoothField (frame D F i) x :=
  gradient_reg D (Eventually.of_forall (parts_smooth K hf i))

theorem frame_anti (hf : HolomorphicTuple K F) (i : Idx) (x : X) (v : TX x) :
    K.J x (D.connection (frame D F i) x (K.J x v)) = D.connection (frame D F i) x v :=
  K.gradient_anti (Eventually.of_forall (parts_smooth K hf i)) (parts_trace K hf i x) v

theorem frame_rotate (hf : HolomorphicTuple K F) (i : Fin n) :
    K.rotate (frame D F (Sum.inl i)) = frame D F (Sum.inr i) :=
  (K.gradient_im (K.isCR_of_mvfderiv (hf i).1 (hf i).2)).symm

theorem jacSq_smooth (hf : HolomorphicTuple K F) : ContMDiff Iᵣ R ∞ (jacSq D F) := by
  intro x
  have h := frame_smooth K hf x
  exact det_smooth.contMDiff.contMDiffAt.comp x (smooth_pairing g h h)

/-- At a point of full real rank, the holomorphic tuple supplies a
moving frame. The formula is intrinsic and does not assume any inverse
complex chart is differentiable in the real structure. -/
theorem jacSq_plane_of_basis (hf : HolomorphicTuple K F)
    (h : 0 < jacSq D F x) (b : Module.Basis Idx ℝ (TX x))
    (hb : ∀ i, b i = frame D F i x) (v : TX x) :
    K.planeTrace (fun y => Real.log (jacSq D F y)) x v = 4 * D.ricci x v v := by
  obtain ⟨A,hA,rfl,_⟩ := normal_field D x v
  apply plane_frame K (frame_smooth K hf x) hA h.ne'.isUnit b hb
    (fun i => Eventually.of_forall (frame_anti K hf i))
  rintro (i|i)
  · exact Or.inl ⟨_,frame_rotate K hf i⟩
  · exact Or.inr ⟨_,frame_rotate K hf i⟩

end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
