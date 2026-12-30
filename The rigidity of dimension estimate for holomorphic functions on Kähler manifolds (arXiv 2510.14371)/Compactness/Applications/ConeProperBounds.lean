import Applications.ConeProperLog

/-!
# Quantitative estimates for radial logarithms on a fixed large ball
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


omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem log_eq {y : X} (hp : 0 < R^2 + u y) (hR : 0 < R) :
    radialLog R u y = Real.log ((R^2 + u y) / R^2) :=
  (Real.log_div hp.ne' (by positivity)).symm

theorem log_upper (hu : Sharp K p S δ u) (hR : 0 < R) (hS : R ≤ S)
    (hδ : 0 < δ) (he : δ*S^2 ≤ R^2/1000)
    (ht : 1 ≤ t) (hy : y ∈ ball p S) (hd : dist p y ≤ 2*t*R) :
    radialLog R u y ≤ Real.log (4*t^2) := by
  have hp := (shifted_bounds hu hR hS hδ he hy).1
  rw [log_eq hp hR]
  apply Real.log_le_log (by positivity)
  rw [div_le_iff₀ (by positivity)]
  have h₁ := pow_le_pow_left₀ dist_nonneg hd 2
  have h₂ := mul_le_mul_of_nonneg_right (one_le_pow₀ ht (n:=2)) (sq_nonneg R)
  linarith only [h₁,h₂,he,(abs_le.mp (hu.value y hy)).2,sq_nonneg R]

theorem log_near (hu : Sharp K p S δ u) (hR : 0 < R) (hS : R ≤ S)
    (hδ : 0 < δ) (he : δ*S^2 ≤ R^2/1000)
    (hy : y ∈ ball p S) (hd : dist p y ≤ R/100) :
    radialLog R u y ≤ 11/10000 := by
  have hp := (shifted_bounds hu hR hS hδ he hy).1
  rw [log_eq hp hR]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ dist_nonneg hd 2,he,
    (abs_le.mp (hu.value y hy)).2,sq_nonneg R]

theorem log_far (hu : Sharp K p S δ u) (hR : 0 < R) (hS : R ≤ S)
    (hδ : 0 < δ) (he : δ*S^2 ≤ R^2/1000)
    (hy : y ∈ ball p S) (hd : 7*R/10 ≤ dist p y) :
    14/10000 ≤ radialLog R u y := by
  have hp := (shifted_bounds hu hR hS hδ he hy).1
  have h₁ : ((R^2 + u y) / R^2)⁻¹ ≤ 5/6 := by
    rw [inv_div,div_le_iff₀ hp]
    linarith only [pow_le_pow_left₀ (by positivity) hd 2,he,
      (abs_le.mp (hu.value y hy)).1,sq_nonneg R]
  have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < ((R^2 + u y) / R^2)⁻¹)
  rw [Real.log_inv] at hh
  rw [log_eq hp hR]
  linarith

theorem log_levi (hu : Sharp K p S δ u) (hR : 0 < R) (hS : R ≤ S)
    (hδ : 0 < δ) (he : δ*S^2 ≤ R^2/1000)
    (hy : y ∈ ball p S) (hd : dist p y ≤ 2*R) (v : TX y) :
    1/(16*R^2) * g.inner y v v ≤ K.planeTrace (radialLog R u) y v := by
  have hp := (shifted_bounds hu hR hS hδ he hy).1
  have h₁ : R^2 + u y ≤ 4*R^2 := by
    linarith only [pow_le_pow_left₀ dist_nonneg hd 2,he,
      (abs_le.mp (hu.value y hy)).2,sq_nonneg R]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  refine le_trans ?_ (log_trace hu hR hS hδ he hy v)
  have hn := inner_nonneg g y v
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le h₁ 2)
    (by positivity : 0 ≤ 1/(16*R^2)*g.inner y v v)).trans_eq (by field_simp; ring)

end AtInfinity

end CheegerColding.ConePotential
