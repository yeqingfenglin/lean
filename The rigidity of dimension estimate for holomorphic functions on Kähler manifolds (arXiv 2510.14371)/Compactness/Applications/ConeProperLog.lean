import Applications.ConePotentialBasic
import KahlerRigidity.GlobalPoleTrace
import KahlerRigidity.ContactTrace
import KahlerRigidity.RichbergGeometry

/-!
# Strict positivity of the logarithm of the radial potential

The coefficient of the derivative term in the complex Hessian must
be one. The two components are projections onto orthogonal directions.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle NNReal ENNReal

namespace CheegerColding.ConePotential

open KahlerRigidity KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m n N : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 (m+1)
local notation "TX" => TangentSpace (𝓡 (m+1))
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℂ,Fin n → ℂ)


namespace AtInfinity

open KahlerRigidity.Richberg

variable {K} {p x y : X} {R S δ T t s A c C : ℝ} {u w : X → ℝ}


omit [MeasurableSpace X] [BorelSpace X] in
theorem inner_nonneg (g : RiemannianMetric (m+1) X) (y : X) (v : TX y) :
    0 ≤ g.inner y v v := by
  by_cases hv : v = 0
  · simp [hv]
  exact (g.pos _ _ hv).le

omit [MeasurableSpace X] [BorelSpace X] in
theorem gradient_projection (K : ParallelComplexStructure D) (u : X → ℝ)
    (y : X) (v : TX y) :
    (mvfderiv Iᵣ u y v)^2 + (mvfderiv Iᵣ u y (K.J y v))^2 ≤
      g.inner y (D.gradient u y) (D.gradient u y) * g.inner y v v := by
  let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) := ⟨g.toRiemannianMetric⟩
  let a := mvfderiv Iᵣ u y v
  let b := mvfderiv Iᵣ u y (K.J y v)
  let z := a • v + b • K.J y v
  have h₁ : g.inner y (D.gradient u y) z = a^2 + b^2 := by
    unfold z a b
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,D.inner_gradient,D.inner_gradient]
    ring
  have h₂ : g.inner y z z = (a^2+b^2) * g.inner y v v := by
    have h : g.inner y (K.J y v) v = 0 :=
      (g.symm _ _ _).trans (K.inner_rotate_self y v)
    simp only [z,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,K.isometry,h,
      K.inner_rotate_self]
    ring
  have hz : g.inner y (D.gradient u y) z * g.inner y (D.gradient u y) z ≤
      g.inner y (D.gradient u y) (D.gradient u y) * g.inner y z z :=
    real_inner_mul_inner_self_le (D.gradient u y) z
  rw [h₁,h₂,mul_left_comm (g.inner y (D.gradient u y) (D.gradient u y))] at hz
  change a^2+b^2 ≤ _
  rcases (add_nonneg (sq_nonneg a) (sq_nonneg b)).eq_or_lt with he|hp
  · rw [← he]
    exact mul_nonneg (inner_nonneg g _ _) (inner_nonneg g _ _)
  exact le_of_mul_le_mul_left hz hp

def radialLog (R : ℝ) (u : X → ℝ) (y : X) := Real.log (R^2 + u y) - Real.log (R^2)

theorem shifted_bounds (hu : Sharp K p S δ u) (hR : 0 < R) (hS : R ≤ S)
    (hδ : 0 < δ) (he : δ*S^2 ≤ R^2/1000) (hy : y ∈ ball p S) :
    0 < R^2 + u y ∧ δ * (R^2 + u y) ≤ R^2/500 := by
  have hd : dist p y ≤ S := (dist_comm _ _).trans_le (mem_ball.mp hy).le
  obtain ⟨hl,hh⟩ := abs_le.mp (hu.value y hy)
  have h' := pow_le_pow_left₀ hR.le hS 2
  have h₁ : 0 < R^2 + u y := by linarith only [hl,he,sq_nonneg (dist p y),sq_pos_of_pos hR]
  have h₂ : R^2 + u y ≤ 2*S^2 := by
    linarith only [hh,he,h',pow_le_pow_left₀ dist_nonneg hd 2,sq_nonneg S]
  exact ⟨h₁,by linarith only [mul_le_mul_of_nonneg_left h₂ hδ.le,he]⟩

theorem log_trace (hu : Sharp K p S δ u) (hR : 0 < R) (hS : R ≤ S)
    (hδ : 0 < δ) (he : δ*S^2 ≤ R^2/1000) (hy : y ∈ ball p S) (v : TX y) :
    R^2 * g.inner y v v ≤ (R^2 + u y)^2 * K.planeTrace (radialLog R u) y v := by
  have hs (z : X) (hz : z ∈ ball p S) := (shifted_bounds hu hR hS hδ he hz).1
  have hg : SmoothGerm (m+1) (fun z => Real.log (R^2+u z)) y := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    have hu' : ContMDiffAt Iᵣ IR ∞ (fun t => R^2 + u t) z :=
      contMDiffAt_const.add (hu.smooth z)
    have hl : ContMDiffAt IR IR ∞ Real.log (R^2 + u z) :=
      (Real.contDiffAt_log.mpr (hs z hz).ne').contMDiffAt
    exact hl.comp z hu'
  have hconst : SmoothGerm (m+1) (fun _ : X => Real.log (R^2)) y :=
    Eventually.of_forall contMDiff_const
  have hp := shifted_bounds hu hR hS hδ he hy
  unfold radialLog
  rw [K.planeTrace_sub hg hconst,planeTrace_constant,sub_zero,
    K.pole_shift_trace isOpen_ball hy hu.smooth.contMDiffOn hp.1]
  have hn := inner_nonneg g y v
  have h₁ := mul_le_mul_of_nonneg_left (hu.levi y hy v) hp.1.le
  have h₂ := mul_le_mul_of_nonneg_right (hu.gradient y hy) hn
  linarith only [h₁,h₂,gradient_projection K u y v,
    mul_le_mul_of_nonneg_right hp.2 hn,mul_le_mul_of_nonneg_right he hn,
    mul_nonneg (sq_nonneg R) hn]

end AtInfinity

end CheegerColding.ConePotential
