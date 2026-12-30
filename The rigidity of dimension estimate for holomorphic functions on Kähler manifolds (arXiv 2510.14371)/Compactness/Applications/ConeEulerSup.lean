import Applications.ConeEulerMean
import KahlerRigidity.UniformEulerBasic

/-!
# From mean errors to uniform approximation on the inner ball

The constants in the interior mean inequality are independent of
the center and the radius. A common tolerance suffices for the finite
collection of growth degrees.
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

open GrowthApproximation

theorem sup_of_mean (ha : K.AtlasCompatible n) (hm : 0 < m)
    (hdim : m+1 = 2*n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hvol : MaximalVolumeGrowth g.volumeMeasure n)
    (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (p : X) (R : ℝ), 0 < R → ∀ F ∈ holomorphicAlgebra n,
      ∀ M : ℝ, 0 ≤ M → MeanBound g.volumeMeasure (ball p (2*R)) (fun x => ‖F x‖^2) (η*M^2) →
      ∀ x ∈ ball p R, ‖F x‖ ≤ ε*M := by
  obtain ⟨C,hC,h⟩ := local_shell_mean K ha hm hdim hc hd hb hvol
  obtain ⟨_,b,_,hb',_,hu⟩ := cone_volume_bounds K hdim hc hd hb hvol
  refine ⟨ε^2/(C*b),by positivity,?_⟩
  intro p R hR F hF M hM hv x hx
  have hh : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ,ℂ) F := hF
  have he := h p (2*R) (by positivity) F hh.mdifferentiableOn hv.integrable x
    (by rw [dist_comm]; linarith [mem_ball.mp hx])
  have h₁ := hu p (2*R) (by positivity)
  suffices hs : ‖F x‖^2 ≤ (ε*M)^2 from le_of_sq_le_sq hs (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2*R)^(2*n))
  refine he.trans ((mul_le_mul_of_nonneg_left (hv.le.trans (mul_le_mul_of_nonneg_left
    h₁ (by positivity))) hC.le).trans_eq ?_)
  field_simp

theorem sup_on_layers (ha : K.AtlasCompatible n) (hm : 0 < m)
    (hdim : m+1 = 2*n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hvol : MaximalVolumeGrowth g.volumeMeasure n)
    (S : GrowthSplitting (holomorphicAlgebra n) p d) (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ R : ℝ in atTop, ∀ a ∈ S.degrees, ∀ f ∈ S.space a,
      ∀ F ∈ holomorphicAlgebra n, MeanBound g.volumeMeasure (ball p (2*R)) (fun x => ‖F x‖^2)
        (meanCost m * θ * maxModulus p f (32*R)^2) →
      ∀ x ∈ ball p R, ‖F x‖ ≤ ε * maxModulus p f R := by
  let _ := proper_of_complete hc hd
  obtain ⟨η,hη,h⟩ := sup_of_mean K ha hm hdim hc hd hb hvol hε
  let B := 2 * (32:ℝ)^(d:ℝ)
  have hB : 0 < B := by unfold B; positivity
  have hC := meanCost_pos m
  let θ := η / (meanCost m * B^2)
  have hθ : 0 < θ := by unfold θ; positivity
  have hs : ∀ᶠ R : ℝ in atTop, ∀ a ∈ S.degrees, ∀ f ∈ S.space a,
      maxModulus p f (32*R) ≤ 2 * 32^a * maxModulus p f R :=
    (eventually_all_finset S.degrees).mpr fun a ha => S.uniform a ha _ (by norm_num)
  refine ⟨θ,hθ,?_⟩
  filter_upwards [hs,eventually_gt_atTop (0:ℝ)] with R hr hR
  intro a ha f hf F hF hmean
  have hcont : Continuous f := MDifferentiable.continuous (S.le a ha hf).1
  have hM := modulus_nonneg p hcont hR
  have hM' := modulus_nonneg p hcont (by positivity : 0 < 32*R)
  have hl : maxModulus p f (32*R) ≤ B * maxModulus p f R :=
    (hr a ha f hf).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1:ℝ) ≤ 32) (S.bounded a ha)) (by norm_num)) hM)
  refine h p R hR F hF _ hM (hmean.weaken ?_)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM' hl 2) (mul_pos hC hθ).le).trans_eq
  unfold θ
  field_simp

end CheegerColding.ConeEuler
