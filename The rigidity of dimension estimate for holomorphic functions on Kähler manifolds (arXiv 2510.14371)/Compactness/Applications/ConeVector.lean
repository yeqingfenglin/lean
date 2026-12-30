import Applications.ConeVectorMean

/-!
# Approximation of a radial gradient by a holomorphic tangent field

First choose the strength of a shifted quadratic weight. Then fix the
Hessian tolerance. Both choices are independent of the scale.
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


theorem choose_strength (m : ℕ) (hε : 0 < ε) :
    ∃ a δ : ℝ, 9 ≤ a ∧ 0 < δ ∧ δ ≤ 1/1024 ∧
      loss a δ * (16:ℝ)^(m+1) ≤ ε := by
  have ht : Tendsto (fun a : ℝ => -(a/512)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by norm_num))
  have h : Tendsto (fun a => loss a 0 * (16:ℝ)^(m+1)) atTop (𝓝 0) := by
    simpa only [loss,mul_zero,zero_add,zero_mul,Function.comp_apply] using
      (((Real.tendsto_exp_atBot.comp ht).const_mul (32 * cutoffCost)).mul_const ((16:ℝ)^(m+1)))
  obtain ⟨a,ha,hle⟩ := ((eventually_ge_atTop 9).and (h.eventually (gt_mem_nhds hε))).exists
  have hc : ContinuousWithinAt (fun δ => loss a δ * (16:ℝ)^(m+1)) (Ioi 0) 0 := by
    unfold loss
    fun_prop
  have hs : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ 1/1024 ∧
      loss a δ * (16:ℝ)^(m+1) ≤ ε := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1/1024 by norm_num)),hc.eventually (gt_mem_nhds hle)]
      with δ hδ hδ' hε'
    exact ⟨hδ,hδ'.le,hε'.le⟩
  obtain ⟨δ,hδ,hδ',hb⟩ := hs.exists
  exact ⟨a,δ,ha,hδ,hδ',hb⟩

variable {K}

theorem scale_cost (hδ : 0 < δ)
    (hε : loss a δ * (16:ℝ)^(m+1) ≤ ε)
    (hv : g.volumeMeasure.real (ball p R) ≤
      (16:ℝ)^(m+1) * g.volumeMeasure.real (ball p (R/16))) :
    2*(R/3)^2 * (loss a δ * g.volumeMeasure.real (ball p R)) ≤
      ε * R^2 * g.volumeMeasure.real (ball p (R/16)) := by
  have h := loss_pos a hδ
  calc
    _ ≤ R^2 * (loss a δ * ((16:ℝ)^(m+1) * g.volumeMeasure.real (ball p (R/16)))) :=
      mul_le_mul (by nlinarith only [sq_nonneg R]) (mul_le_mul_of_nonneg_left hv h.le)
        (mul_nonneg h.le measureReal_nonneg) (sq_nonneg _)
    _ = (loss a δ * (16:ℝ)^(m+1)) * R^2 * g.volumeMeasure.real (ball p (R/16)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε (sq_nonneg _))
      measureReal_nonneg

end RadialField

open RadialField ConePole
variable [ConnectedSpace X] [ChartedSpace (Fin n → ℂ) X]

/-- Holomorphic approximation of the radial vector at any sufficiently
large sharp scale. The tolerance does not depend on the potential. -/
theorem vector_approximation (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hvol : MaximalVolumeGrowth g.volumeMeasure n)
    (hsolve : VectorSolve K n) (p : X) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ R : ℝ in atTop, ∀ u, Sharp K p R δ u →
      ∃ L : Module.End ℂ (X → ℂ), ∃ V : TM,
        (∀ f ∈ holomorphicAlgebra n, L f ∈ holomorphicAlgebra n) ∧
        (∀ f ∈ holomorphicAlgebra n, ∀ᵐ x ∂g.volumeMeasure,
          L f x = mvfderiv Iᵣ f x (V x)) ∧
        (∀ x, ∃ v : TX x, ∀ f ∈ holomorphicAlgebra n,
          L f x = mvfderiv Iᵣ f x v) ∧
        MeanBound g.volumeMeasure (ball p (R/16))
          (fun x => g.inner x (V x - D.gradient u x) (V x - D.gradient u x)) (ε * R^2) := by
  let _ : ProperSpace X := proper_of_complete hc hd
  obtain ⟨a,δ,ha,hδ,hδ',hsmall⟩ := choose_strength m hε
  have hout := cone_outer K hm hdim hc hd hb hvol p
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_gt_atTop 0,adapted_eventually hout ha hδ'] with R hR hw
  intro u hu
  obtain ⟨θ,hθ⟩ := hw u hu
  obtain ⟨χ,hχ⟩ := cutoff_exists K hc hd hb p (show 0 < R/2 by positivity)
  obtain ⟨L,V,hL,hV,ht,hi,he⟩ := hsolve p (R/3) (by positivity) θ
    hθ.smooth hθ.strict hθ.levi (χ • D.gradient u)
    (datum_smooth hu hχ) (datum_support hR hχ u)
  have hbnd := (transfer_bound hR hχ hθ hi he)
  refine ⟨L,V,hL,hV,ht,hbnd.1,hbnd.2.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (energy_cost hu hχ hθ hδ' hR) (by positivity)).trans
    (scale_cost hδ hsmall (radial_volume K hc hd hb p hR))

end CheegerColding.ConePotential
