import KahlerRigidity.VectorHolomorphicBasic
import KahlerRigidity.LiuPluriharmonic

/-!
# The antiholomorphic derivative of the action on a function

For a holomorphic function and a smooth tangent field the two Hessian
terms cancel. The remaining derivative is controlled by the full
antiholomorphic energy density of the field.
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
local notation "IT" => ((𝓡 m).prod (𝓡 m))

variable {V W A : (y : X) → TangentSpace (𝓡 m) y} {θ : X → ℝ} {x : X}

variable {a b : X → ℝ} {Ω : Set X}

/-- The Cauchy–Riemann relation between the two real components. -/
def CRPair (Ω : Set X) (a b : X → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ w, mvfderiv Iᵣ a x (K.J x w) = -mvfderiv Iᵣ b x w

theorem action_derivative (D : LeviCivitaData g) (ha : ContMDiff Iᵣ R ∞ a)
    (hA : ContMDiff Iᵣ IT ∞ (T% A)) (x : X) (w : TX x) :
    mvfderiv Iᵣ (fun z => mvfderiv Iᵣ a z (A z)) x w =
      D.hessian a x (A x) w + mvfderiv Iᵣ a x (D.connection A x w) := by
  simp_rw [← D.inner_gradient a]
  rw [inner_derivative D (Eventually.of_forall (D.contMDiff_gradient ha))
    (Eventually.of_forall hA),← D.hessian_eq_inner_connection_gradient (ha x),D.hessian_symm ha]

theorem dbar_action (ho : IsOpen Ω)
    (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b)
    (hcr : CRPair K Ω a b) (hA : ContMDiff Iᵣ IT ∞ (T% A))
    (hx : x ∈ Ω) (w : TX x) :
    g.inner x (UniformWeight.dbar K (fun z => mvfderiv Iᵣ a z (A z))
      (fun z => mvfderiv Iᵣ b z (A z)) x) w =
    g.inner x (D.gradient a x) (dbar K A x w) := by
  rw [UniformWeight.dbar,map_add,add_apply,K.skew,D.inner_gradient,D.inner_gradient,
    action_derivative D ha hA,action_derivative D hb hA,
    (K.hessian_im_on ho ha.contMDiffOn hb.contMDiffOn hcr hx (A x) w).2,
    D.inner_gradient,dbar_apply,map_add,hcr x hx]
  ring

theorem dbar_action_bound (A : TM) (x : X) (u w : TX x) :
    g.inner x u (dbar K A x w) ^ 2 ≤
      (g.inner x u u * g.inner x w w) * energy K A A x := by
  let e := g.orthonormalBasis x
  let s := fun i => g.inner x w (e i)
  let t := fun i => g.inner x u (dbar K A x (e i))
  have he : (∑ i, s i * t i) = g.inner x u (dbar K A x w) := by
    unfold s t e
    simp_rw [← smul_eq_mul,← map_smul,← map_sum,resolve_metric]
  have hs : (∑ i, (s i)^2) = g.inner x w w := by
    unfold s e
    simp_rw [pow_two,← smul_eq_mul,← map_smul,← map_sum,resolve_metric]
  have ht : (∑ i, (t i)^2) ≤ g.inner x u u * energy K A A x := by
    rw [energy,Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => UniformWeight.metric_cauchy g x _ _
  rw [← he,mul_comm (g.inner x u u),mul_assoc]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ s t
  rw [hs] at h
  exact h.trans (mul_le_mul_of_nonneg_left ht (UniformWeight.inner_nonneg g x w))

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
