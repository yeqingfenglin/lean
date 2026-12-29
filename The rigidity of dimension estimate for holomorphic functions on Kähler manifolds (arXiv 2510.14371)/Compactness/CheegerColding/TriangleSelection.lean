import CheegerColding.RadialCost

/-!
# Nested segment selection with prescribed endpoint neighborhoods

The first averaging step selects y. The second step controls both the
error on the long segment and the averaged error from y to its points.
The smallness threshold is uniform even in collapsing families.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric
open scoped ENNReal

theorem positive_ratio_scale (W : ℝ) {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ β ∧ ENNReal.ofReal δ * ENNReal.ofReal W ≤ ENNReal.ofReal τ := by
  let B := max W 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨min β (τ/B),lt_min hβ (by positivity),min_le_left _ _,?_⟩
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans
    ((le_div_iff₀ hB).mp (min_le_right _ _))

set_option maxHeartbeats 650000 in
/-- Given any three points in the closed half-ball, perturb all three by
less than ρ so that the segment and the joining family have small error
in parameter time. The auxiliary measurable F also excludes all bad
radial endpoints along almost every time of the chosen segment. -/
theorem select_triangle (m : ℕ) {R ρ ε : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R/2) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {X : Type*} [MetricSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
      [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
      {g : RiemannianMetric (m+1) X} (D : LeviCivitaData g),
    MetricComplete g → (∀ x y, dist x y = (g.edist x y).toReal) →
    ∀ {k : ℝ}, 0 ≤ k → k ≤ 1 →
    (∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v) →
    ∀ {o : X} {f : X → ℝ≥0∞}, Continuous f →
    (∫⁻ z in ball o (3*(3*R)), f z ∂g.volumeMeasure) ≤
      ENNReal.ofReal δ * g.volumeMeasure (ball o (3*(3*R))) →
    ∀ a b c : X, a ∈ closedBall o (R/2) → b ∈ closedBall o (R/2) → c ∈ closedBall o (R/2) →
    ∃ x ∈ ball a ρ, ∃ z ∈ ball b ρ, ∃ y ∈ ball c ρ, ∃ F : X → ℝ≥0∞,
      UniqueInterpolation x z ∧ Measurable F ∧
      (∀ w, f w ≤ F w) ∧ (∀ w, timeCost f y w ≤ F w) ∧
      (∀ w, F w ≠ ⊤ → RegularRay g y w) ∧ timeCost F x z < ENNReal.ofReal ε := by
  have hR : 0 < R := by linarith
  have hR' : 0 < 3*R := by positivity
  let W (r : ℝ) := growthConstant (m+1) 1 (4*r) ρ
  obtain ⟨τ,hτ,hpair⟩ := uniform_time_cost m hR hε (ENNReal.ofReal (W R)) ENNReal.ofReal_ne_top
  obtain ⟨β,hβ,hfirst⟩ := uniform_time_cost m hR' (half_pos hτ)
    (ENNReal.ofReal (W (3*R))) ENNReal.ofReal_ne_top
  obtain ⟨δ,hδ,hδβ,hδW⟩ := positive_ratio_scale (W (3*R)) (half_pos hτ) hβ
  refine ⟨δ,hδ,?_⟩
  intro X _ _ _ _ _ _ g D hc hd k hk hk' hRic o f hf hi a b c ha hb hcin
  let μ := g.volumeMeasure
  let _ : μ.IsOpenPosMeasure := g.volumeMeasure_isOpenPosMeasure
  let _ : ProperSpace X := proper_of_complete hc hd
  let V := ball o (3*R)
  let U := ball o (3*(3*R))
  have hpos (x : X) : μ (ball x ρ) ≠ 0 :=
    (isOpen_ball.measure_pos μ (nonempty_ball.mpr hρ)).ne'
  have hsub (x) (hx : x ∈ closedBall o (R/2)) : ball x ρ ⊆ ball o R :=
    ball_subset_ball' (by linarith [mem_closedBall.mp hx])
  have hv : V ⊆ U := ball_subset_ball (by linarith : 3*R ≤ 3*(3*R))
  have hcu : ball c ρ ⊆ V := (hsub _ hcin).trans (ball_subset_ball (by linarith))
  have hcvol := endpoint_volume_ratio D hc hd hk hk' hRic hρ
    (by linarith : ρ ≤ 3*R) (closedBall_subset_closedBall (by linarith : R/2 ≤ 3*R) hcin)
  have hvvol : μ U ≤ ENNReal.ofReal (W (3*R)) * μ V :=
    hcvol.trans (mul_le_mul_right (measure_mono hcu) _)
  have hv0 := (isOpen_ball.measure_pos μ (nonempty_ball.mpr hR' : V.Nonempty)).ne'
  have hfc := hfirst D hc hd hk hk' hRic measurableSet_ball measurableSet_ball hcu
    (Subset.refl V) (hpos c) hv0 hcvol hvvol hf.measurable
    (hi.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hδβ) _))
  obtain ⟨y,hy,hyc⟩ := select_first_of_double_lt measurableSet_ball hfc
  obtain ⟨F,hF,hfF,hcost,hreg,hFI⟩ := exists_radial_cost hc hd hR (hsub _ hcin hy) hf
  have hI : (∫⁻ w in V, F w ∂μ) ≤ ENNReal.ofReal τ * μ V := by
    have hif : (∫⁻ w in V, f w ∂μ) ≤ ENNReal.ofReal (τ/2) * μ V := by
      refine (lintegral_mono_set hv).trans (hi.trans ((mul_le_mul_right hvvol _).trans ?_))
      rw [← mul_assoc]
      exact mul_le_mul_left hδW _
    rw [hFI]
    refine (add_le_add hif hyc.le).trans_eq ?_
    rw [← add_mul,← ENNReal.ofReal_add (half_pos hτ).le (half_pos hτ).le,add_halves]
  have hratio (x) (hx : x ∈ closedBall o (R/2)) :
      μ V ≤ ENNReal.ofReal (W R) * μ (ball x ρ) :=
    endpoint_volume_ratio D hc hd hk hk' hRic hρ (by linarith)
      (closedBall_subset_closedBall (by linarith : R/2 ≤ R) hx)
  have hpc := hpair D hc hd hk hk' hRic measurableSet_ball measurableSet_ball
    (hsub _ ha) (hsub _ hb) (hpos a) (hpos b) (hratio _ ha) (hratio _ hb) hF hI
  have hu (x) (hx : x ∈ ball a ρ) : ∀ᵐ z ∂μ.restrict (ball b ρ), UniqueInterpolation x z := by
    have hbx : ball b ρ ⊆ ball x (2*R) := (hsub _ hb).trans
      (ball_subset_ball' (by linarith only [mem_ball.mp (hsub _ ha hx),dist_comm o x]))
    exact ae_restrict_of_ae_restrict_of_subset hbx (ae_unique_segment g (by omega) hc hd x _
      (by positivity))
  obtain ⟨x,hx,z,hz,hu',hsmall⟩ := exists_pair_of_lintegral_lt measurableSet_ball
    measurableSet_ball hu hpc
  exact ⟨x,hx,z,hz,y,hy,F,hu',hF,hfF,hcost,hreg,hsmall⟩

end CheegerColding
