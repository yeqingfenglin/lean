import Applications.ConeEulerGradient

/-!
# Transferring the radial estimate to an actual holomorphic action

Compare the two directional derivatives almost everywhere. Integrate
their squared difference on a common ball and use volume comparison
to restrict the radial error to that ball.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter Metric MeasureTheory PoincareMT
open scoped Topology ContDiff Manifold Bundle

namespace CheegerColding.ConeEuler

open KahlerRigidity KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure
open KahlerRigidity.ExtremalSplit ConePotential RadialFrequency

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {p x : X} {R ε α M : ℝ} {f : X → ℂ}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "TX" => TangentSpace (𝓡 (m+1))

def meanCost (m : ℕ) : ℝ :=
  2 * (gradientCost m * 32^2 + frameCost m (1/16))

theorem meanCost_pos (m : ℕ) : 0 < meanCost m := by
  have hg := gradientCost_pos m
  have hf := frameCost_pos m (by norm_num : (0:ℝ) < 1/16)
  unfold meanCost
  positivity

theorem sum_sq (a b : ℂ) : ‖a+b‖^2 ≤ 2 * (‖a‖^2 + ‖b‖^2) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans
  nlinarith only [sq_nonneg (‖a‖ - ‖b‖)]

theorem mean_error (ha : K.AtlasCompatible n) (hm : 0 < m)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hR : 0 < R) (hε : 0 < ε)
    (hf : f ∈ holomorphicAlgebra n)
    {u : X → ℝ} {V : ∀ x : X, TX x} {F : X → ℂ} (hF : Continuous F)
    (he : ∀ᵐ x ∂g.volumeMeasure, F x = mvfderiv Iᵣ f x (V x))
    (hv : MeanBound g.volumeMeasure (ball p (2*R))
      (fun x => g.inner x (V x - D.gradient u x) (V x - D.gradient u x)) (ε * (32*R)^2))
    (hu : MeanBound g.volumeMeasure (ball p (32*R))
      (fun x => ‖mvfderiv Iᵣ f x (D.gradient u x) - (α:ℂ)*f x‖^2)
      (ε * maxModulus p f (32*R)^2)) :
    MeanBound g.volumeMeasure (ball p (2*R))
      (fun x => ‖F x - (α:ℂ)*f x‖^2)
      (meanCost m * ε * maxModulus p f (32*R)^2) := by
  let _ := proper_of_complete hc hd
  let _ := g.volumeMeasure_isLocallyFinite
  let M := maxModulus p f (32*R)
  let A := gradientCost m * M^2/R^2
  have hA : 0 ≤ A := by have := gradientCost_pos m; unfold A; positivity
  have hvol := frame_volume D hc hd (K.ricci_nonneg hb) (by positivity : 0 < 32*R)
    (by norm_num : (0:ℝ) < 1/16) (q:=p) (x:=p) (s:=2*R)
    (by rw [dist_self]; positivity) (by linarith) (by linarith)
  have hr := frame_restrict hu (fun _ => sq_nonneg _) (by positivity)
    (ball_subset_ball (by linarith)) hvol
  have hsum := ((hv.mul hA).add hr).mul (by norm_num : (0:ℝ) ≤ 2)
  have hcont : Continuous f := MDifferentiable.continuous hf
  have hi := UniformWeight.integral_on_ball (μ:=g.volumeMeasure)
    ((hF.sub (continuous_const.mul hcont : Continuous (fun x => (α:ℂ)*f x))).norm.pow 2)
    p (2*R)
  refine ⟨hi,(integral_mono_ae hi hsum.integrable ?_).trans (hsum.le.trans ?_)⟩
  · filter_upwards [ae_restrict_of_ae he,ae_restrict_mem measurableSet_ball] with x hx hball
    have h := differential_bound K ha hm hc hd hb hR hf hball (V x - D.gradient u x)
    rw [map_sub] at h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add h le_rfl) (by norm_num))
    change ‖F x - (α:ℂ)*f x‖^2 ≤ 2 * (_ + ‖mvfderiv Iᵣ f x (D.gradient u x) - (α:ℂ)*f x‖^2)
    rw [hx]
    simpa only [sub_add_sub_cancel] using sum_sq
      (mvfderiv Iᵣ f x (V x) - mvfderiv Iᵣ f x (D.gradient u x))
      (mvfderiv Iᵣ f x (D.gradient u x) - (α:ℂ)*f x)
  · apply le_of_eq
    unfold A M meanCost
    field_simp

end CheegerColding.ConeEuler
