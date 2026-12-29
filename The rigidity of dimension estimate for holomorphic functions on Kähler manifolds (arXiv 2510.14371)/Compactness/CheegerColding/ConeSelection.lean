import CheegerColding.SpokeChoice
import CheegerColding.RadialChoice

/-!
# A single good radius for two comparison vertices

For a prescribed time the second vertex can be a lift of an arbitrary
radial interpolation point in the limit. This will locate the selected
radius even before uniqueness in the limit is known.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric
open scoped ENNReal

set_option maxHeartbeats 800000 in
theorem select_cone_configuration (m : ℕ) {R s ρ η : ℝ}
    (hs : 0 < s) (hρ : 0 < ρ) (hρR : ρ ≤ R/2) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {X : Type*} [MetricSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
      [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
      {g : RiemannianMetric (m+1) X} (D : LeviCivitaData g),
    MetricComplete g → (∀ x y, dist x y = (g.edist x y).toReal) →
    ∀ {k : ℝ}, 0 ≤ k → k ≤ 1 →
    (∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v) →
    ∀ {o : X} {f : X → ℝ≥0∞}, Continuous f →
    (∫⁻ x in ball o (3*(3*R)), f x ∂g.volumeMeasure) ≤
      ENNReal.ofReal δ * g.volumeMeasure (ball o (3*(3*R))) →
    ∀ {P : X → ℝ≥0∞}, Measurable P →
    (∫⁻ x in ball o (3*(3*R)), P x ∂g.volumeMeasure) ≤
      ENNReal.ofReal δ * g.volumeMeasure (ball o (3*(3*R))) →
    ∀ x y b : X, x ∈ closedBall o (R/2) → y ∈ closedBall o (R/2) → b ∈ closedBall o (R/2) →
    ∃ z ∈ ball x ρ, ∃ y' ∈ ball y ρ, ∃ b' ∈ ball b ρ, ∃ γ G,
      SmoothSegment g o z γ ∧ Measurable G ∧ (∀ u, P u ≤ G u) ∧
      SpokeCost g f y' η G ∧ SpokeCost g f b' η G ∧
      (∫⁻ t in Ioo s 1, G (γ t)) < ENNReal.ofReal η := by
  have hR : 0 < R := by linarith
  let W (u : ℝ) := growthConstant (m+1) 1 (4*u) ρ
  obtain ⟨τ,hτ,hselect⟩ := uniform_radial_choice m (show 0 < 3*R by positivity) hs hη
    (ENNReal.ofReal (W R)) ENNReal.ofReal_ne_top
  let β := min η (τ/5)
  have hβ : 0 < β := lt_min hη (by positivity)
  obtain ⟨θ,hθ,haux⟩ := uniform_spoke m hρ hρR hβ
  obtain ⟨δ,hδ,hδθ,hδW⟩ := positive_ratio_scale (W (3*R)) hβ hθ
  refine ⟨δ,hδ,?_⟩
  intro X _ _ _ _ _ _ g D hc hd k hk hk' hRic o f hf hi P hP hpi x y b hx hy hb
  let μ := g.volumeMeasure
  let _ : μ.IsOpenPosMeasure := g.volumeMeasure_isOpenPosMeasure
  let V := ball o (3*R)
  let U := ball o (3*(3*R))
  have hsub : ball x ρ ⊆ V := ball_subset_ball' (by linarith [mem_closedBall.mp hx])
  have hwu : μ U ≤ ENNReal.ofReal (W (3*R)) * μ V := by
    apply (endpoint_volume_ratio D hc hd hk hk' hRic hρ
      (by linarith : ρ ≤ 3*R) (closedBall_subset_closedBall (by linarith : R/2 ≤ 3*R) hx)).trans
    exact mul_le_mul_right (measure_mono hsub) _
  have hp : (∫⁻ w in V, P w ∂μ) ≤ ENNReal.ofReal β * μ V := by
    refine (lintegral_mono_set (show V ⊆ U from ball_subset_ball (by linarith))).trans
      (hpi.trans ((mul_le_mul_right hwu _).trans ?_))
    rw [← mul_assoc]
    exact mul_le_mul_left hδW _
  have hh := haux D hc hd hk hk' hRic hf (hi.trans (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal hδθ) _))
  obtain ⟨y',hy',T,hT,hyT,hTi⟩ := hh y hy
  obtain ⟨b',hb',S,hS,hbS,hSi⟩ := hh b hb
  let G := fun u => P u + (T u + S u)
  have hG : Measurable G := hP.add (hT.add hS)
  have hgi : (∫⁻ w in V, G w ∂μ) ≤ ENNReal.ofReal τ * μ V := by
    unfold G
    rw [lintegral_add_left hP,lintegral_add_left hT]
    refine (add_le_add hp (add_le_add hTi hSi)).trans ?_
    rw [← add_mul,← add_mul,← ENNReal.ofReal_add (by positivity : 0 ≤ 2*β) (by positivity),
      ← ENNReal.ofReal_add hβ.le (by positivity)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (by linarith only [show β ≤ τ/5 from min_le_right _ _])) _
  have hpos := (isOpen_ball.measure_pos μ (nonempty_ball.mpr hρ : (ball x ρ).Nonempty)).ne'
  have hratio := endpoint_volume_ratio D hc hd hk hk' hRic hρ (by linarith : ρ ≤ R)
    (closedBall_subset_closedBall (by linarith : R/2 ≤ R) hx)
  obtain ⟨z,hz,γ,hγ,hsmall⟩ := hselect D hc hd hk hk' hRic measurableSet_ball hsub hpos
    hratio hG hgi
  exact ⟨z,hz,y',hy',b',hb',γ,G,hγ,hG,fun _ => le_self_add,
    hyT.mono (min_le_left _ _) (fun _ => le_self_add.trans le_add_self),
    hbS.mono (min_le_left _ _) (fun _ => le_add_self.trans le_add_self),hsmall⟩

end CheegerColding