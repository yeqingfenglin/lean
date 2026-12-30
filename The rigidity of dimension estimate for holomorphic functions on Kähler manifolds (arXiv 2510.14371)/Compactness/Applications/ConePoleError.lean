import Applications.ConePoleCutoff
import Applications.ConePoleMean

/-!
# The weighted error of a child cutoff

A lower bound on the weight is needed only on the transition annulus.
The error constant is independent of the pole regularization.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle NNReal ENNReal

namespace CheegerColding.ConePotential

open KahlerRigidity KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m n N : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℂ,Fin n → ℂ)

namespace ConePole

open UniformWeight RiemannianMetric

variable {q x : X} {R r s a c A B L C M ε : ℝ} {u χ φ : X → ℝ} {f : X → ℂ}


variable {K} {V W : ℝ}

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem constant_gradient (D : LeviCivitaData g)
    (h : χ =ᶠ[𝓝 x] fun _ => a) : D.gradient χ x = 0 := by
  apply (g.inner_isInvertible x).injective
  ext w
  rw [D.inner_gradient,Poincare.mvfderiv_eq_of_eventuallyEq h,mvfderiv_const,zero_apply]
  simp

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Cutoff.weighted_energy (h : Cutoff D x s χ)
    (hc : 0 < c) (hR : 0 < R) (hs : c*R ≤ s)
    (hw : ∀ y ∈ ball q R, s/4 ≤ dist x y → dist x y ≤ s/3 → W ≤ φ y)
    (y : X) (hy : y ∈ ball q R) :
    g.inner y (D.gradient χ y) (D.gradient χ y) * Real.exp (-φ y) ≤
      (cutoffCost/(c*R)^2)*Real.exp (-W) := by
  have hnn := cutoffCost_pos
  by_cases h₁ : dist x y < s/4
  · have hh : χ =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [(continuous_const.dist continuous_id).continuousAt.eventually
        (gt_mem_nhds h₁)] with z hz using h.one z (show dist x z < s/4 from hz).le
    rw [constant_gradient D hh]
    simp only [map_zero,zero_mul]
    positivity
  by_cases h₂ : s/3 < dist x y
  · have hh : χ =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(continuous_const.dist continuous_id).continuousAt.eventually
        (lt_mem_nhds h₂)] with z hz using h.zero z (show s/3 < dist x z from hz).le
    rw [constant_gradient D hh]
    simp only [map_zero,zero_mul]
    positivity
  have hd := div_le_div_of_nonneg_left hnn.le (by positivity : 0 < (c*R)^2)
    (pow_le_pow_left₀ (mul_pos hc hR).le hs 2)
  exact mul_le_mul ((h.gradient y).trans hd)
    (Real.exp_le_exp.mpr (neg_le_neg (hw y hy (le_of_not_gt h₁) (le_of_not_gt h₂))))
    (Real.exp_pos _).le (by positivity)

def loss (B V c : ℝ) := B * cutoffCost / c^2 * V

theorem loss_pos (hB : 0 < B) (hV : 0 < V) (hc : 0 < c) : 0 < loss B V c := by
  have := cutoffCost_pos
  unfold loss
  positivity

variable [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

omit [ConnectedSpace X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem Cutoff.approximation [ProperSpace X] (h : Cutoff D x s χ)
    (hB : 0 < B) (hc : 0 < c) (hR : 0 < R) (hs : c*R ≤ s)
    (hv : g.volumeMeasure.real (ball q R) ≤ V*R^(2*n))
    (hφ : ContMDiff Iᵣ IR ∞ φ)
    (hw : ∀ y ∈ ball q R, s/4 ≤ dist x y → dist x y ≤ s/3 → W ≤ φ y)
    (hf : MDifferentiableOn IC 𝓘(ℂ,ℂ) f (ball q (3*R/5)))
    (hi : IntegrableOn (error f χ φ) (ball q (3*R/5)) g.volumeMeasure)
    (he : (∫ y in ball q (3*R/5), error f χ φ y ∂g.volumeMeasure) ≤ B * R^2 *
      ∫ y in ball q R, g.inner y (dbar K χ (fun _ => 0) y) (dbar K χ (fun _ => 0) y) *
        Real.exp (-φ y) ∂g.volumeMeasure) :
    Approximation n g.volumeMeasure (ball q (3*R/5)) R
      (loss B V c * Real.exp (-W)) f χ φ := by
  let _ := g.volumeMeasure_isLocallyFinite
  have hd (y : X) : dbar K χ (fun _ => 0) y = D.gradient χ y := by
    have h₀ : (fun _ : X => (0:ℝ)) =ᶠ[𝓝 y] fun _ => 0 := EventuallyEq.rfl
    rw [dbar,constant_gradient D h₀,map_zero,add_zero]
  simp_rw [hd] at he
  refine ⟨hf,hi,he.trans ?_⟩
  have hj := integrable_ball_of_continuous (ν:=g.volumeMeasure)
    ((D.continuous_inner_gradient h.smooth h.smooth).mul hφ.continuous.neg.rexp) q R
  have h₁ := setIntegral_mono_on hj (integrableOn_const measure_ball_lt_top.ne)
    measurableSet_ball (h.weighted_energy hc hR hs hw)
  rw [setIntegral_const,smul_eq_mul] at h₁
  have hn := cutoffCost_pos
  refine (mul_le_mul_of_nonneg_left
    (h₁.trans (mul_le_mul_of_nonneg_right hv (by positivity))) (by positivity : 0 ≤ B*R^2)).trans_eq ?_
  unfold loss
  field_simp

end ConePole

end CheegerColding.ConePotential
