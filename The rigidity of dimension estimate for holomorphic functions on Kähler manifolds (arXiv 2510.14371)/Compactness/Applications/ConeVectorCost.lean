import Applications.ConeVectorWeight

/-!
# The weighted cost of localizing the radial gradient

The radial Hessian error is paid on the full ball. The derivative of
the cutoff is paid only on the outer shell, with the exponential gain
from the radial weight.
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


set_option quotPrecheck false
local notation "TM" => (∀ x : X, TangentSpace (𝓡 (m+1)) x)
local notation "IT" => ((𝓡 (m+1)).prod (𝓡 (m+1)))

namespace RadialField

open VectorWeight ConePole

variable {p x y : X} {R δ a ε : ℝ} {u θ χ : X → ℝ}


variable {K}

theorem datum_smooth (hu : Sharp K p R δ u) (hχ : Cutoff D p (R/2) χ) :
    ContMDiff Iᵣ IT ∞ (T% (χ • D.gradient u)) :=
  fun y => (hχ.smooth y).smul_section (D.contMDiff_gradient hu.smooth y)

theorem cutoff_cost (hu : Sharp K p R δ u) (hχ : Cutoff D p (R/2) χ)
    (hw : Adapted K p R a θ) (hδ : δ ≤ 1/1024) (hR : 0 < R)
    (hx : x ∈ ball p (R/3)) :
    4 * g.inner x (D.gradient χ x) (D.gradient χ x) *
        g.inner x (D.gradient u x) (D.gradient u x) * Real.exp (-θ x) ≤
      32 * cutoffCost * Real.exp (-(a/512)) := by
  have hx' : x ∈ ball p R := ball_subset_ball (by linarith) hx
  have ht := hχ.weighted_energy (φ:=θ) (q:=p) (R:=R/3) (c:=3/2) (by norm_num)
    (by positivity) (by linarith) (fun y hy h₁ _ => hw.shell y hy h₁) x hx
  have hg := gradient_sq_le hu hδ hx'
  have hp := cutoffCost_pos
  calc
    _ = (g.inner x (D.gradient χ x) (D.gradient χ x) * Real.exp (-θ x)) *
        (4*g.inner x (D.gradient u x) (D.gradient u x)) := by ring
    _ ≤ (cutoffCost / (3/2*(R/3))^2 * Real.exp (-(a/512))) * (4*(2*R^2)) := by
      exact mul_le_mul ht (mul_le_mul_of_nonneg_left hg (by norm_num))
        (mul_nonneg (by norm_num) (UniformWeight.inner_nonneg _ _ _)) (by positivity)
    _ = _ := by field_simp; ring

theorem weighted_energy_le (hu : Sharp K p R δ u) (hχ : Cutoff D p (R/2) χ)
    (hw : Adapted K p R a θ) (hδ : δ ≤ 1/1024) (hR : 0 < R) (x : X) :
    VectorWeight.energy K (χ • D.gradient u) (χ • D.gradient u) x * Real.exp (-θ x) ≤
      8 * Real.exp a * hessianError D u x + 32 * cutoffCost * Real.exp (-(a/512)) := by
  have hp := cutoffCost_pos
  have hh := hessianError_nonneg D u x
  by_cases hx : x ∈ ball p (R/3)
  · refine (mul_le_mul_of_nonneg_right
      (energy_product_le K hχ.smooth (D.contMDiff_gradient hu.smooth) x) (Real.exp_pos _).le).trans ?_
    rw [add_mul]
    refine add_le_add ?_ (cutoff_cost hu hχ hw hδ hR hx)
    have h₁ : 2 * χ x ^ 2 ≤ 2 := by
      simpa using mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hχ.range x).1 (hχ.range x).2 2) (by norm_num : (0:ℝ) ≤ 2)
    have h₂ := Real.exp_le_exp.mpr (show -θ x ≤ a by linarith only [hw.low x hx])
    have h₃ := mul_le_mul h₁ (energy_gradient_le K u x)
      (VectorWeight.energy_nonneg K _ _) (by norm_num)
    exact (mul_le_mul h₃ h₂ (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  · have hz := VectorWeight.dbar_zero K (datum_smooth hu hχ)
      (fun hs => hx (datum_support hR hχ u hs))
    simp only [VectorWeight.energy,hz,zero_apply,map_zero,Finset.sum_const_zero,zero_mul]
    positivity


def loss (a δ : ℝ) : ℝ :=
  8 * Real.exp a * δ + 32 * cutoffCost * Real.exp (-(a/512))

theorem loss_pos (a : ℝ) (hδ : 0 < δ) : 0 < loss a δ := by
  have := cutoffCost_pos
  unfold loss
  positivity

theorem energy_cost [ProperSpace X]
    (hu : Sharp K p R δ u) (hχ : Cutoff D p (R/2) χ)
    (hw : Adapted K p R a θ) (hδ : δ ≤ 1/1024) (hR : 0 < R) :
    (∫ x, VectorWeight.energy K (χ • D.gradient u) (χ • D.gradient u) x *
      Real.exp (-θ x) ∂g.volumeMeasure) ≤ loss a δ * g.volumeMeasure.real (ball p R) := by
  let _ := g.volumeMeasure_isLocallyFinite
  let Z := χ • D.gradient u
  have hZ : ContMDiff Iᵣ IT ∞ (T% Z) := datum_smooth hu hχ
  let F := fun x => VectorWeight.energy K Z Z x * Real.exp (-θ x)
  have hzero (x : X) (hx : x ∉ ball p R) : F x = 0 := by
    have hs : x ∉ tsupport Z := fun h =>
      hx (ball_subset_ball (by linarith : R/3 ≤ R) (datum_support hR hχ u h))
    simp [F,VectorWeight.energy,VectorWeight.dbar_zero K hZ hs]
  have hm := (hu.hessianMean.mul (show 0 ≤ 8 * Real.exp a by positivity)).add
    (MeanBound.const (μ := g.volumeMeasure) (S := ball p R) measure_ball_lt_top.ne
      (32 * cutoffCost * Real.exp (-(a/512))))
  have hf : IntegrableOn F (ball p R) g.volumeMeasure :=
    integrable_ball_of_continuous
      ((VectorWeight.energy_smooth K hZ hZ).continuous.mul hw.smooth.continuous.neg.rexp) p R
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=ball p R) (f:=F) hzero]
  exact (hm.mono measurableSet_ball hf (fun x _ => weighted_energy_le hu hχ hw hδ hR x)).le


end RadialField
end CheegerColding.ConePotential
