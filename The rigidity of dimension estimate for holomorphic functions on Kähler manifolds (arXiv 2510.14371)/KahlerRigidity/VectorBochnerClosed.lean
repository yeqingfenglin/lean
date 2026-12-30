import KahlerRigidity.HolomorphicPolarization
import KahlerRigidity.VectorBochnerLinear
import KahlerRigidity.VectorBochnerBilinear
import KahlerRigidity.VectorBochnerFlux

/-!
# Closedness of the tangent-valued antiholomorphic differential

The skew part of the second derivative is the curvature. The two
curvature corrections cancel by the (1,1) type of the connection.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => EuclideanSpace ℝ (Fin m)
local notation "TX" => TangentSpace (𝓡 m)
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
local notation "IT" => ((𝓡 m).prod 𝓘(ℝ, H))

variable {V W A : (y : X) → TangentSpace (𝓡 m) y} {θ : X → ℝ} {x : X}

theorem nabla_anti (hV : ContMDiff Iᵣ IT ∞ (T% V))
    (x : X) (a b : TX x) :
    nabla K V x a (K.J x b) = -K.J x (nabla K V x a b) := by
  let B := FiberBundle.extend H b
  let C := fun y => dbar K V y (B y)
  have hB : SmoothField B x := extend_reg b
  have hC : SmoothField C x := dbar_reg K (Eventually.of_forall hV) hB
  have he : (fun y => dbar K V y (K.rotate B y)) + K.rotate C = 0 := by
    funext y
    simp [C,rotate,dbar_anti]
  have h := D.connection.isCovariantDerivativeOnUniv.add
    ((dbar_smoothAt K (hV x) (K.rotate_reg hB).self_of_nhds).mdifferentiableAt (by simp))
    ((K.rotate_reg hC).self_of_nhds.mdifferentiableAt (by simp))
  have hh := congrArg (fun Y => D.connection Y x a) he
  change D.connection _ x a = D.connection (0 : TM) x a at hh
  rw [D.connection.isCovariantDerivativeOnUniv.zero,h,add_apply,nabla_field K hV (K.rotate_reg hB)] at hh
  have hC' : D.connection (K.rotate C) x a = K.J x (D.connection C x a) :=
    K.parallel C x hC.self_of_nhds a
  have hB' : D.connection (K.rotate B) x a = K.J x (D.connection B x a) :=
    K.parallel B x hB.self_of_nhds a
  rw [hC',hB',dbar_anti] at hh
  unfold C at hh
  rw [nabla_field K hV hB,map_add] at hh
  simp only [B,rotate,FiberBundle.extend_apply_self,zero_apply] at hh
  rw [← add_eq_zero_iff_eq_neg]
  refine Eq.trans ?_ hh
  abel

open private interchange from KahlerRigidity.HolomorphicPolarization

theorem curvature_pair_rotation (x : X) (a b w : TX x) :
    D.curvature x (K.J x a) (K.J x b) w = D.curvature x a b w := by
  apply (g.inner_isInvertible x).injective
  ext c
  change D.curvatureTensor x (K.J x a) (K.J x b) c w = D.curvatureTensor x a b c w
  rw [interchange (D := D) x (K.J x a),K.rotate_pair,interchange (D := D) x c]

theorem dbar_closed (hV : ContMDiff Iᵣ IT ∞ (T% V))
    (x : X) (a b : TX x) :
    nabla K V x a b + K.J x (nabla K V x (K.J x a) b) =
      nabla K V x b a + K.J x (nabla K V x (K.J x b) a) := by
  let A := FiberBundle.extend H a
  let B := FiberBundle.extend H b
  have hA : SmoothField A x := extend_reg a
  have hB : SmoothField B x := extend_reg b
  have hJA := K.rotate_reg hA
  have hJB := K.rotate_reg hB
  have hv : SmoothField V x := Eventually.of_forall hV
  have h₁ := ddField_comm D hA hB hv
  have h₂ := ddField_comm D hJA hJB hv
  have h₃ := ddField_comm D hA hJB hv
  have h₄ := ddField_comm D hJA hB hv
  have hp : D.curvature x (K.J x (A x)) (B x) (V x) =
      -D.curvature x (A x) (K.J x (B x)) (V x) := by
    apply (g.inner_isInvertible x).injective
    ext c
    rw [map_neg (g.inner x)]
    change D.curvatureTensor x (K.J x (A x)) (B x) c (V x) =
      -D.curvatureTensor x (A x) (K.J x (B x)) c (V x)
    rw [D.curvatureTensor_swap_first,K.swap_J_first]
  change ddField D (K.rotate A) (K.rotate B) V x - ddField D (K.rotate B) (K.rotate A) V x =
    D.curvature x (K.J x (A x)) (K.J x (B x)) (V x) at h₂
  rw [curvature_pair_rotation K] at h₂
  rw [show D.curvature x (K.rotate A x) (B x) (V x) = _ from hp] at h₄
  have hx : ddField D A (K.rotate B) V x + ddField D (K.rotate A) B V x =
      ddField D B (K.rotate A) V x + ddField D (K.rotate B) A V x := by
    rw [sub_eq_iff_eq_add.mp h₄,sub_eq_iff_eq_add.mp h₃]
    unfold rotate
    abel
  have ha : A x = a := FiberBundle.extend_apply_self ..
  have hb : B x = b := FiberBundle.extend_apply_self ..
  rw [← ha,← hb,nabla_ddField K hV A hB,nabla_ddField K hV B hA]
  change _ + K.J x (nabla K V x (K.rotate A x) (B x)) =
    _ + K.J x (nabla K V x (K.rotate B x) (A x))
  rw [nabla_ddField K hV (K.rotate A) hB,nabla_ddField K hV (K.rotate B) hA]
  rw [map_add,K.sq,map_add,K.sq,sub_eq_iff_eq_add.mp h₁,sub_eq_iff_eq_add.mp h₂]
  have hy := congrArg (K.J x) hx
  rw [map_add,map_add] at hy
  rw [eq_sub_of_add_eq hy]
  abel

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
