import CheegerColding.RadialInterval
import CheegerColding.RadialCost

/-!
# One good radius for a measurable penalty

A lower semicontinuous majorant controls the cost at all points, not
just almost everywhere in the ambient space. This permits penalties
on the exceptional set for a finite family of auxiliary endpoints.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric
open scoped ENNReal

theorem uniform_radial_choice (m : ℕ) {R s ε : ℝ} (hR : 0 < R) (hs : 0 < s)
    (hε : 0 < ε) (W : ℝ≥0∞) (hW : W ≠ ⊤) :
    ∃ τ : ℝ, 0 < τ ∧
    ∀ {X : Type*} [MetricSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
      [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
      {g : RiemannianMetric (m+1) X} (D : LeviCivitaData g),
    MetricComplete g → (∀ x y, dist x y = (g.edist x y).toReal) →
    ∀ {k : ℝ}, 0 ≤ k → k ≤ 1 →
    (∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v) →
    ∀ {o : X} {B : Set X}, MeasurableSet B → B ⊆ ball o R → g.volumeMeasure B ≠ 0 →
      g.volumeMeasure (ball o R) ≤ W * g.volumeMeasure B →
    ∀ {f : X → ℝ≥0∞}, Measurable f →
    (∫⁻ z in ball o R, f z ∂g.volumeMeasure) ≤ ENNReal.ofReal τ * g.volumeMeasure (ball o R) →
    ∃ z ∈ B, ∃ γ, SmoothSegment g o z γ ∧ (∫⁻ t in Ioo s 1, f (γ t)) < ENNReal.ofReal ε := by
  let C := radialIntervalConstant m R s
  have hC : C ≠ ⊤ := by unfold C radialIntervalConstant; finiteness
  obtain ⟨τ,hτ,ht⟩ := time_cost_scale hW hC (ENNReal.ofReal_pos.mpr hε)
  refine ⟨τ,hτ,?_⟩
  intro X _ _ _ _ _ _ g D hc hd k hk hk' hRic o B hB hsub hpos hv f hf hi
  let _ : ProperSpace X := proper_of_complete hc hd
  let μ := g.volumeMeasure
  let V := ball o R
  have hV := (measure_mono hsub).trans_lt (measure_ball_lt_top (μ := μ))
  let _ : IsFiniteMeasure (μ.restrict V) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨F,hfF,hF,hI⟩ := exists_le_lowerSemicontinuous_lintegral_ge (μ.restrict V) f hf
    (mul_ne_zero (ENNReal.ofReal_pos.mpr hτ).ne' ((pos_iff_ne_zero.mpr hpos).trans_le (measure_mono hsub)).ne')
  have hI' := hI.trans (add_le_add_left hi _)
  have hsmall : C * (∫⁻ z in V, F z ∂μ) < ENNReal.ofReal ε * μ B := by
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_mul_left hpos hV.ne ht)
    calc
      _ ≤ C * (ENNReal.ofReal τ * (W * μ B) + ENNReal.ofReal τ * (W * μ B)) := by
        apply (mul_le_mul_right hI' C).trans
        gcongr
      _ = 2*C*ENNReal.ofReal τ*W * μ B := by ring
      _ ≤ _ := by gcongr; norm_num
  obtain ⟨z,hz,γ,hγ,hγ'⟩ := radial_select_lsc D hc hd hk hk' hRic hR hs hB hsub hF hsmall
  exact ⟨z,hz,γ,hγ,(lintegral_mono fun t => hfF (γ t)).trans_lt hγ'⟩

end CheegerColding