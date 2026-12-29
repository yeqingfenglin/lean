import CheegerColding.FrameRank
import CheegerColding.FrameLipschitz
import CheegerColding.CenterSeparation
import CheegerColding.VolumeCenter

/-!
# A simple preimage in a harmonic coordinate ball

The chosen point has full rank and separates from every point of a
fixed ball. Its position can be constrained to a smaller ball.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate RiemannianMetric
open scoped ENNReal

theorem simple_frame_center (m : ℕ) {L v : ℝ} (hL : 1 ≤ L) (hv : 0 < v) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {k : ℝ}
        (M : RicciModel m k X), k ≤ 1 → ∀ o : X, v ≤ M.volume.real (ball o 1) →
        ∀ u : Fin (m+1) → X → ℝ,
        (letI := M.charts
         letI := M.smooth
         ApproximateFrame M.D o L η u) →
        letI := M.charts
        ∃ p ∈ ball o (1/32), Function.Injective (fderiv ℝ
          (frameMap u ∘ (chartAt (EuclideanSpace ℝ (Fin (m+1))) p).symm)
          (chartAt (EuclideanSpace ℝ (Fin (m+1))) p p)) ∧
          ∀ x ∈ ball o (1/4), dist p x ≤ 2 * dist (frameMap u p) (frameMap u x) := by
  have hL' := zero_lt_one.trans_le hL
  have hN : 0 ≤ ((m+1:ℕ):ℝ)*L := by positivity
  obtain ⟨α,ha,ha',hu⟩ := separation_tolerance hN
  obtain ⟨δ,τ,hδ,hτ,hτ',hsmall,hsmall'⟩ := chart_cost_tolerance m hL hv ha
  obtain ⟨b,hb,H⟩ := many_volume_centers m 1 (by simp)
    (by norm_num : (0:ℝ) < 1/32) (by norm_num) hτ
  obtain ⟨η,hη,hη',he⟩ := choose_frame_tolerance m L hb
  refine ⟨η,hη,?_⟩
  intro X _ _ _ k M hk o ho u F
  let _ := M.connected
  let _ := M.charts
  let _ := M.smooth
  let _ := M.proper
  let E := frameHess M.D u L (b/2)
  have hE : Continuous E := continuous_frameHess M.D F.smooth L _
  have hn : ∀ y, 0 ≤ E y := frameHess_nonneg M.D u L (half_pos hb)
  obtain ⟨S,_,hsub,hvol,hgood⟩ := H M hk o 1 zero_lt_one le_rfl
    (coordinateGram M.D u) E (continuous_coordinateGram M.D F.smooth) hE
    (coordinateGram_nonneg _ _) hn
    (F.gram.trans (mul_le_mul_of_nonneg_right hη' measureReal_nonneg)) (F.bound (half_pos hb) he)
  have hpos : 0 < M.volume.real (ball o (1/32)) :=
    ENNReal.toReal_pos (isOpen_ball.measure_ne_zero _ (nonempty_ball.mpr (by norm_num)))
      measure_ball_lt_top.ne
  obtain ⟨p,hp⟩ : S.Nonempty := by
    by_contra! h
    simp [h] at hvol
    linarith
  have hp' : p ∈ ball o (1/4) := ball_subset_ball (by norm_num) (hsub hp)
  obtain ⟨hg,hcost⟩ := hgood p hp
  refine ⟨p,hsub hp,frameMap_full_rank M.D F.smooth (hg.trans hτ')
    (fun i => F.lip i _ (ball_subset_ball (by norm_num) hp')) ?_,?_⟩
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hg (by positivity))
    linarith only [hsmall',ha',show 0 < ((m+1:ℕ):ℝ)*δ by positivity]
  · intro x hx
    apply separation_of_cost (μ := M.volume) hE hN ha ha' hu hτ.le hδ
      (chartLower_pos m hv ha) hsmall
    · linarith only [dist_triangle_right p x o,mem_ball.mp hp',mem_ball.mp hx]
    · exact fun s hs hs' => M.chart_lower hk hv ho ha (by linarith) hx hs hs'
    · simpa only [one_mul] using hcost
    · exact fun _ hy => F.lipschitz M.complete M.intrinsic hL hx hy
    · exact F.local_estimate M.complete M.intrinsic hL (half_pos hb) ha hp' hg hτ' hsmall'

end CheegerColding