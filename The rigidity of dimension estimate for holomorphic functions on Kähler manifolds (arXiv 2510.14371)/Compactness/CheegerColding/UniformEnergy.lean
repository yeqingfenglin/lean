import CheegerColding.HarmonicEnergy
import CheegerColding.UniformHarmonic

/-!
# Uniform harmonic splitting functions on almost nonnegative Ricci manifolds

The constants preceding the source manifold include the desired average
error. The input has no harmonic, segment, measure or volume hypotheses.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate

def harmonicLip (m : ℕ) : ℝ := Real.sqrt (128 * (4*(m:ℝ)+24))

theorem harmonicLip_pos (m : ℕ) : 0 < harmonicLip m := by
  unfold harmonicLip
  positivity

private theorem choose_energy_scale (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t^2 < ε ∧ C*t ≤ ε := by
  have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ := (h.pow 2).eventually (gt_mem_nhds (show (0:ℝ)^2 < ε by simpa))
  have h₂ := (h.const_mul C).eventually (gt_mem_nhds (show C*0 < ε by simpa))
  obtain ⟨t,ht,ht',ht'',ht'''⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((h.eventually (gt_mem_nhds zero_lt_one)).and (h₁.and h₂))).exists
  exact ⟨t,ht,ht'.le,ht'',ht'''.le⟩

/-- Uniform approximation on the closed R-ball, with small *averages* of
the squared gradient defect and of the squared Hessian norm on the open
R-ball. Smooth compact support is obtained by extension outside the region
where harmonicity is needed. -/
theorem uniform_harmonic_energy (m : ℕ) (hm : 0 < m) (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) :
    ∃ δ T : ℝ, 0 < δ ∧ 0 < T ∧
      ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {k : ℝ}
        (M : RicciModel m k X), k ≤ δ →
      ∀ a b o : X, T ≤ dist a o → T ≤ dist b o → excess a b o < δ →
        letI := M.charts
        letI := M.smooth
        ∃ u : X → ℝ, ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ u ∧ HasCompactSupport u ∧
          (∀ x ∈ closedBall o R, M.D.laplacian u x = 0) ∧
          (∀ x ∈ closedBall o R, |u x - (dist o a - dist x a)| < ε) ∧
          (∀ x ∈ closedBall o R, M.g.tangentNorm x (M.D.gradient u x) ≤ harmonicLip m) ∧
          (∫ x in ball o R, splittingError M.D u x ∂M.g.volumeMeasure) ≤
            ε * M.g.volumeMeasure.real (ball o R) := by
  obtain ⟨t,ht,ht1,hte,htC⟩ := choose_energy_scale
    (splittingCost m (harmonicLip m) * growthConstant (m+1) 1 (R+10) R) hε
  let S := R+10
  have hS : 0 < S := by unfold S; positivity
  obtain ⟨δ,T,hδ,hT,H⟩ := uniform_harmonic_approximation m hm (2*S) (t^2)
    (by positivity) (by positivity)
  refine ⟨min t δ,max S T,lt_min ht hδ, hS.trans_le (le_max_left _ _),?_⟩
  intro X _ _ _ k M hk a b o ha hb he
  let _ := M.connected
  let _ := M.charts
  let _ := M.smooth
  let _ : ProperSpace X := M.proper
  obtain ⟨h,_,hh,hbnd,hg⟩ := H M (hk.trans (min_le_right _ _)) a b o
    ((le_max_right _ _).trans ha) ((le_max_right _ _).trans hb) (he.trans_le (min_le_right _ _))
  rw [show 2*S/2 = S by ring] at hg
  have hsub := ball_subset_ball (x := o) (by unfold S; linarith : S+5 ≤ 2*S)
  obtain ⟨u,hu,huc,hu'⟩ := extend_from_ball M.D M.intrinsic (hh.1.mono hsub)
  have h₀ (x) (hx : x ∈ closedBall o S) : M.D.laplacian u x = 0 := by
    rw [M.D.laplacian_eq_of_eventuallyEq (hu' x hx)]
    exact hh.2 x (closedBall_subset_ball (by linarith : S < 2*S) hx)
  have h₁ (x) (hx : x ∈ closedBall o S) : |u x - (dist o a - dist x a)| < t^2 := by
    rw [(hu' x hx).self_of_nhds]
    exact hbnd x (closedBall_subset_closedBall (by linarith : S ≤ 2*S) hx)
  have h₂ (x) (hx : x ∈ closedBall o S) :
      M.g.tangentNorm x (M.D.gradient u x) ≤ harmonicLip m := by
    have heq : M.D.gradient u x = M.D.gradient h x := by
      unfold LeviCivitaData.gradient
      rw [Poincare.mvfderiv_eq_of_eventuallyEq (hu' x hx)]
    rw [heq]
    exact Real.sqrt_le_sqrt (hg x hx)
  have hRS := closedBall_subset_closedBall (x := o) (by unfold S; linarith : R ≤ S)
  refine ⟨u,hu,huc,fun x hx => h₀ x (hRS hx),fun x hx => (h₁ x (hRS hx)).trans hte,
    fun x hx => h₂ x (hRS hx),?_⟩
  exact (harmonic_splitting_error M.D hm M.complete M.intrinsic M.nonneg M.ricci hR
    (harmonicLip_pos m).le ht ht1 (hk.trans (min_le_left _ _)) ((le_max_left _ _).trans ha)
    hu huc (fun x hx => h₀ x (ball_subset_closedBall hx))
    (fun x hx => (h₁ x (ball_subset_closedBall hx)).le)
    (fun x hx => h₂ x (ball_subset_closedBall hx))).trans
      (mul_le_mul_of_nonneg_right htC measureReal_nonneg)

end CheegerColding
