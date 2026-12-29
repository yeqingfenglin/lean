import CheegerColding.FluxFrame
import CheegerColding.SphereMass

/-!
# A sharp dyadic drop inequality

The leading term of the Green identity gives the difference of
consecutive Euclidean volume ratios. Its error can be summed over
scales after averaging in the center.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate
open scoped ENNReal

theorem integral_ofReal_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : X → ℝ} (hF : Integrable F μ) {G : X → ℝ≥0∞} (hG : Measurable G)
    {c : ℝ} (hc : 0 ≤ c) (hle : ∀ᵐ x ∂μ, F x ≤ c * (G x).toReal) :
    ENNReal.ofReal (∫ x, F x ∂μ) ≤ ENNReal.ofReal c * ∫⁻ x, G x ∂μ := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hF,← lintegral_const_mul _ hG]
  apply (ENNReal.ofReal_le_of_le_toReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
  apply lintegral_mono_ae
  filter_upwards [hle] with x hx
  exact (ENNReal.ofReal_le_ofReal hx).trans (by
    rw [ENNReal.ofReal_mul hc]
    exact mul_le_mul_right ENNReal.ofReal_toReal_le _)

def scaleCost {X : Type*} [MetricSpace X] [MeasurableSpace X] (n : ℕ)
    (μ : Measure X) (E : X → ℝ) (s : ℝ) (p : X) : ℝ≥0∞ :=
  ENNReal.ofReal (s / s^n) *
    ∫⁻ x in ball p s, timeCost (fun z => ENNReal.ofReal (E z)) p x ∂μ

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}
  {D : LeviCivitaData g} {p : X} {R M s : ℝ} {E : X → ℝ} {u : Fin (m+1) → X → ℝ}

theorem HarmonicFrame.flux_drop (F : HarmonicFrame D p R M E u)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hnull : ∀ r : ℝ, 0 < r → g.volumeMeasure (sphere p r) = 0)
    (hs : 0 < s) (hsR : s ≤ R) (hM : 0 ≤ M) (he : Continuous E) (hn : ∀ y, 0 ≤ E y) :
    ENNReal.ofReal (g.volumeMeasure.real (ball p (s/2)) / (s/2)^(m+1) -
      g.volumeMeasure.real (ball p s) / s^(m+1)) ≤
        ENNReal.ofReal (fluxConstant (m+1) M) * scaleCost (m+1) g.volumeMeasure E s p := by
  let _ : ProperSpace X := proper_of_complete hc hd
  let μ := g.volumeMeasure.restrict (ball p s)
  let n := m+1
  let G := timeCost (fun z => ENNReal.ofReal (E z)) p
  let f := fun i => fluxForm D p (u i) s
  have hflux (i) : Integrable (f i) μ ∧ (∫ x, f i x ∂μ) = 0 :=
    harmonic_flux D p hs hd hnull (F.smooth i) (F.compact i)
      (fun y hy => F.harmonic i y (ball_subset_ball hsR hy))
  have hu := integrable_finsetSum Finset.univ (f := f) (fun i _ => (hflux i).1)
  have hz : (∫ x, ∑ i, f i x ∂μ) = 0 := by
    rw [integral_finsetSum _ (fun i _ => (hflux i).1)]
    simp only [fun i => (hflux i).2,Finset.sum_const_zero]
  let w := fun r x => ballWeight n r (dist p x)
  have hw (r : ℝ) : Integrable (w r) μ := (integrable_ballWeight n r p).integrableOn
  let H := fun x => w (s/2) x - w s x - (∑ i, f i x) / (n:ℝ)
  have hi : Integrable H μ := ((hw _).sub (hw _)).sub (hu.div_const _)
  have hv : (∫ x, H x ∂μ) = g.volumeMeasure.real (ball p (s/2)) / (s/2)^n -
      g.volumeMeasure.real (ball p s) / s^n := by
    unfold H
    have hw' : Integrable (fun x => w (s/2) x - w s x) μ := (hw _).sub (hw _)
    rw [integral_sub hw' (hu.div_const (n:ℝ)),
      integral_sub (hw _) (hw _),integral_div,hz,zero_div,sub_zero]
    exact congrArg₂ (· - ·) (integral_ballWeight _ _ (half_le_self hs.le))
      (integral_ballWeight _ _ le_rfl)
  have hG : Measurable G := measurable_timeCost (ENNReal.continuous_ofReal.comp he) _
  have hn' : 0 < (n:ℝ) := by unfold n; positivity
  have hc' := fluxConstant_nonneg n hM
  rw [← hv,scaleCost,← mul_assoc,← ENNReal.ofReal_mul hc']
  apply integral_ofReal_bound hi hG (by positivity)
  have hae : ∀ᵐ x ∂g.volumeMeasure, dist p x ≠ s/2 := by
    rw [ae_iff]
    apply measure_mono_null _ (hnull _ (half_pos hs))
    intro x hx
    rw [mem_sphere,dist_comm]
    exact not_not.mp hx
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_unique_segment g (by omega) hc hd p s hs,
    ae_restrict_of_ae (g.ae_mDifferentiableAt_distance p),ae_restrict_of_ae hae] with x hx h₁ h₂ h₃
  have hh := F.pointwise hc hd hs hsR (by rw [dist_comm]; exact hx) h₃ ⟨h₁,h₂⟩ hM he hn
  apply le_of_mul_le_mul_left _ hn'
  unfold H
  rw [mul_sub,mul_div_cancel₀ _ hn'.ne']
  exact hh

end CheegerColding
