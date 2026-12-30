import Applications.ConePoleError

/-!
# The global cost of a localized cutoff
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

open ConePole

variable {K} {p x y : X} {R S δ T t s A c C : ℝ} {u w : X → ℝ}

open RiemannianMetric

variable {χ φ : X → ℝ} {f : X → ℂ} {Z W V : ℝ}

omit [MeasurableSpace X] [BorelSpace X] in
theorem cutoff_support (h : Cutoff D x s χ) :
    tsupport χ ⊆ closedBall x (s/3) := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  rw [mem_closedBall,dist_comm]
  exact le_of_not_gt fun hh => hy (h.zero y hh.le)

omit [MeasurableSpace X] [BorelSpace X] in
theorem cutoff_transition (h : Cutoff D x s χ) (hg : D.gradient χ y ≠ 0) :
    s/4 ≤ dist x y ∧ dist x y ≤ s/3 := by
  constructor
  · by_contra! hd
    have hc : χ =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [(continuous_const.dist continuous_id).continuousAt.eventually
        (gt_mem_nhds hd)] with z hz using h.one z (show dist x z < s/4 from hz).le
    apply hg
    apply (g.inner_isInvertible y).injective
    ext v
    rw [D.inner_gradient,Poincare.mvfderiv_eq_of_eventuallyEq hc,mvfderiv_const,zero_apply]
    simp
  · have ht : y ∈ tsupport χ := by
      by_contra hy
      exact hg (D.gradient_eq_zero_of_notMem_tsupport hy)
    exact (dist_comm _ _).trans_le (mem_closedBall.mp (cutoff_support h ht))

variable [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem global_cost [ProperSpace X] (h : Cutoff D x s χ)
    (hZ : 0 < Z) (hc : 0 < c) (hR : 0 < R) (hs : c*R ≤ s) (hs' : s ≤ R/12)
    (hv : g.volumeMeasure.real (ball x R) ≤ V*R^(2*n))
    (hφ : ContMDiff Iᵣ IR ∞ φ)
    (hw : ∀ y, s/4 ≤ dist x y → dist x y ≤ s/3 → W ≤ φ y)
    (hf : MDifferentiable IC 𝓘(ℂ,ℂ) f)
    (hi : Integrable (error f χ φ) g.volumeMeasure)
    (he : (∫ y, error f χ φ y ∂g.volumeMeasure) ≤ Z * R^2 *
      ∫ y, g.inner y (D.gradient χ y) (D.gradient χ y) *
        Real.exp (-φ y) ∂g.volumeMeasure) :
    Approximation n g.volumeMeasure univ R
      (loss Z V c * Real.exp (-W)) f χ φ := by
  let _ := g.volumeMeasure_isLocallyFinite
  refine ⟨hf.mdifferentiableOn,hi.integrableOn,?_⟩
  rw [setIntegral_univ]
  have hsub : tsupport χ ⊆ ball x R :=
    (cutoff_support h).trans (closedBall_subset_ball (by linarith))
  have heq (y : X) (hy : y ∉ ball x R) :
      g.inner y (D.gradient χ y) (D.gradient χ y) * Real.exp (-φ y) = 0 := by
    rw [D.gradient_eq_zero_of_notMem_tsupport (mt (@hsub y) hy),map_zero,zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=ball x R)
    (f:=fun y => g.inner y (D.gradient χ y) (D.gradient χ y) * Real.exp (-φ y)) heq] at he
  have hj := integrable_ball_of_continuous (ν:=g.volumeMeasure)
    ((D.continuous_inner_gradient h.smooth h.smooth).mul hφ.continuous.neg.rexp) x R
  have h₁ := setIntegral_mono_on hj (integrableOn_const measure_ball_lt_top.ne)
    measurableSet_ball (h.weighted_energy hc hR hs (fun y _ => hw y))
  rw [setIntegral_const,smul_eq_mul] at h₁
  have hn := cutoffCost_pos
  refine he.trans ((mul_le_mul_of_nonneg_left
    (h₁.trans (mul_le_mul_of_nonneg_right hv (by positivity))) (by positivity : 0 ≤ Z*R^2)).trans_eq ?_)
  unfold loss
  field_simp

end AtInfinity

end CheegerColding.ConePotential
