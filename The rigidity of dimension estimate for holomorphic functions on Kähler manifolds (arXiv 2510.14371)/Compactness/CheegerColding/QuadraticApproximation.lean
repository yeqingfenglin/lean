import CheegerColding.ConeMoments
import CheegerColding.BishopGromov

/-!
# Averaged approximation to squared distance from the volume law

The same potential works for the marked radial family and the joining
segments. The construction allows arbitrary positive normalizations of
the measures and does not require a lower bound on the raw volumes.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate

variable {m : ℕ} {k w : ℕ → ℝ} {c R r : ℝ}
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, BorelSpace (X i)] {p : ∀ i, X i}

theorem quadratic_approximation (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : Tendsto k atTop (𝓝 0))
    (hw : ∀ i, 0 < w i) (hc : 0 < c)
    (hv : ∀ s : ℝ, 0 < s → Tendsto (fun i => w i * (M i).volume.real (ball (p i) s))
      atTop (𝓝 (c*s^(m+1)))) (hr : 0 < r) (hR : r+6 ≤ R/4) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop,
      letI := (M i).charts
      letI := (M i).smooth
      ∃ (ε : ℝ) (F : X i → ℝ), TorsionTest (M i).D (p i) R ε F ∧
        MeanBound (M i).volume (ball (p i) r) (torsionDefect (M i).D (p i) R ε F) η ∧
        MeanBound (M i).volume (ball (p i) r) (coneError (M i).D (p i) R F) η := by
  let _ : ∀ i, ProperSpace (X i) := fun i => (M i).proper
  have hR' : 0 < R := by linarith
  have hM := torsionBound_pos m hR'
  let a (i : ℕ) := 1/((i:ℝ)+1)
  let e (i : ℕ) := torsionLoss m R (k i) (a i) + 2*a i
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e,torsionLoss,mul_zero,zero_add,zero_mul] using
      (((ha.const_mul (2*R)).add (((hk.add ha).mul_const R).mul_const (torsionBound m R))).add
        (ha.const_mul 2))
  obtain ⟨δ,hδ,hmom⟩ := eventually_small_moments hw hv hc hk he hR' hr hη
  filter_upwards [hmom,he.eventually (gt_mem_nhds (show 0 < R^2/4 by positivity)),
    ha.eventually (gt_mem_nhds (half_pos hR')),hk.eventually (gt_mem_nhds zero_lt_one),
    eventually_far_point (fun i => (hw i).le) hv hc hR'] with i hi hei hai hki hp
  let N := M i
  let _ := N.connected
  let _ := N.charts
  let _ := N.smooth
  obtain ⟨z,hz⟩ := hp
  have hai' : 0 < a i := by unfold a; positivity
  have hkn := N.nonneg
  have hei' : 0 ≤ e i := by unfold e torsionLoss; positivity
  obtain ⟨F,hF⟩ := exists_torsion_test N.D hm N.complete N.intrinsic N.nonneg hki.le N.ricci
    hR' hz hai' (by linarith only [hai]) (le_refl (e i)) hei
  obtain ⟨hI,hb⟩ := hF.integral_defect hm N.complete N.intrinsic N.nonneg N.ricci hR'
  have hsub := ball_subset_ball (x := p i) (show r ≤ R by linarith)
  refine ⟨e i,F,hF,⟨hI.mono_set hsub,?_⟩,⟨integrable_ball_of_continuous
    (continuous_coneError _ _ _ hF.smooth) _ _,?_⟩⟩
  · exact (setIntegral_mono_set hI (ae_restrict_of_ae hF.defect_nonneg)
      (Eventually.of_forall fun _ hx => hsub hx)).trans (hb.trans hi.1)
  · exact le_of_mul_le_mul_left ((hF.integral_coneError hm N.complete N.intrinsic N.nonneg hki.le
      N.ricci hR' hei' hr.le hR hδ).trans hi.2) (by positivity : 0 < 2*δ)

end CheegerColding