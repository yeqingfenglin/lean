import CheegerColding.ConeSelection
import CheegerColding.ConeComparison
import CheegerColding.QuadraticApproximation

/-!
# Cosine estimates at two test points in the smooth sources

Both estimates use the same radial interpolation. The two test points
and the outer endpoint may move independently within the half ball.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate
open scoped ENNReal

variable {m : ℕ} {k w : ℕ → ℝ} {c R r : ℝ}
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, BorelSpace (X i)] {p : ∀ i, X i}

set_option maxHeartbeats 1100000 in
theorem eventually_two_cosines (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : Tendsto k atTop (𝓝 0))
    (hw : ∀ i, 0 < w i) (hc : 0 < c)
    (hv : ∀ u : ℝ, 0 < u → Tendsto (fun i => w i * (M i).volume.real (ball (p i) u))
      atTop (𝓝 (c*u^(m+1))))
    {s ρ τ : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hρ : 0 < ρ) (hρR : ρ ≤ R/2) (hτ : 0 < τ) :
    ∀ᶠ i in atTop, ∀ x y b : X i, x ∈ closedBall (p i) (R/2) →
      y ∈ closedBall (p i) (R/2) → b ∈ closedBall (p i) (R/2) →
      ∃ z ∈ ball x ρ, ∃ y' ∈ ball y ρ, ∃ b' ∈ ball b ρ, ∃ v,
        dist (p i) v = s * dist (p i) z ∧ dist v z = (1-s) * dist (p i) z ∧
        s * |dist y' v ^ 2 - coneChord s (dist (p i) z) (dist (p i) y') (dist y' z)| ≤
          (2*(2*R)+5+(2*R)^4)*τ ∧
        s * |dist b' v ^ 2 - coneChord s (dist (p i) z) (dist (p i) b') (dist b' z)| ≤
          (2*(2*R)+5+(2*R)^4)*τ := by
  have hR : 0 < R := by linarith
  let L := 4*(3*(3*R)+6)
  obtain ⟨δ,hδ,hselect⟩ := select_cone_configuration m hs hρ hρR (pow_pos hτ 2)
  have hq := quadratic_approximation hm M hk hw hc hv (show 0 < 3*(3*R) by positivity)
    (show 3*(3*R)+6 ≤ L/4 by unfold L; linarith) hδ
  filter_upwards [hq,hk.eventually (gt_mem_nhds zero_lt_one)] with i hi hk' x y b hx hy hb
  let N := M i
  let _ := N.connected
  let _ := N.charts
  let _ := N.smooth
  let _ : ProperSpace (X i) := N.proper
  obtain ⟨ε,F,hF,hvel,herr⟩ := hi
  obtain ⟨P,hP,hgood,hpi⟩ := hvel.penalty measure_ball_lt_top.ne
    (ae_restrict_of_ae hF.defect_nonneg) hδ.le
    (ae_restrict_of_ae (N.g.ae_mDifferentiableAt_distance (p i)))
  have hcf := ENNReal.continuous_ofReal.comp (continuous_coneError N.D (p i) L hF.smooth)
  have hfi := herr.lintegral measure_ball_lt_top.ne
    (Eventually.of_forall (coneError_nonneg N.D (p i) L F)) hδ.le
  obtain ⟨z,hz,y',hy',b',hb',γ,G,hγ,hG,hPG,hyG,hbG,hsmall⟩ := hselect N.D
    N.complete N.intrinsic N.nonneg hk'.le N.ricci hcf hfi hP hpi x y b hx hy hb
  have hsub (q : X i) (hq : q ∈ closedBall (p i) (R/2)) : ball q ρ ⊆ ball (p i) R :=
    ball_subset_ball' (by linarith only [hρR,mem_closedBall.mp hq])
  have ho (u) (hu : G u ≠ ⊤) := (hgood u (ne_top_of_le_ne_top hu (hPG u))).imp_right
    (fun h => h.trans (ENNReal.toReal_mono hu (hPG u)))
  have hlen (q : X i) (hq : q ∈ ball (p i) R) (t : ℝ) (ht : t ∈ Ioo s 1) :
      dist q (γ t) ≤ 2*R := by
    have hd' : dist (p i) z < R := by rw [dist_comm]; exact mem_ball.mp (hsub x hx hz)
    have hγ' := (hγ.legs t ⟨(hs.trans ht.1).le,ht.2.le⟩).1.trans_le
      (mul_le_of_le_one_left dist_nonneg ht.2.le)
    linarith only [hγ',mem_ball.mp hq,hd',dist_triangle q (p i) (γ t)]
  obtain ⟨h₁,h₂⟩ := hγ.legs s ⟨hs.le,hs'⟩
  have hL : 0 ≤ 2*R := by positivity
  exact ⟨z,hz,y',hy',b',hb',γ s,h₁,h₂,
    hγ.cosine_estimate N.complete N.intrinsic hF hs hs' hτ hL
      (hlen y' (hsub y hy hy')) hG hsmall ho hyG,
    hγ.cosine_estimate N.complete N.intrinsic hF hs hs' hτ hL
      (hlen b' (hsub b hb hb')) hG hsmall ho hbG⟩

end CheegerColding