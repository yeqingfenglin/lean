import CheegerColding.TriangleGeometry
import CheegerColding.TrianglePerturb
import CheegerColding.TriangleSelection
import CheegerColding.UniformEnergy
import CheegerColding.SplittingReduction

/-!
# Calibrated triangles on a finite ball

The energy estimate and the two nested segment estimates yield a
squared-distance comparison at every calibrated pair. All smallness
parameters precede the choice of manifold and vertices.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate
open scoped ENNReal

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

theorem calibrated_triangle_of_selection (D : LeviCivitaData g)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {o x y z x' y' z' : X} {u B : X → ℝ} {s ρ R : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hρ : 0 < ρ) (hρR : ρ ≤ R) (hρs : 6*ρ ≤ s^2)
    (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ u)
    (hB : LipschitzWith 1 B)
    (huB : ∀ w ∈ closedBall o (3*(3*(2*R))), |u w - B w| ≤ ρ)
    (hx : x ∈ closedBall o R) (hz : z ∈ closedBall o R) (hy : y ∈ closedBall o R)
    (hcal : B z - B x = dist x z)
    (hx' : x' ∈ ball x ρ) (hz' : z' ∈ ball z ρ) (hy' : y' ∈ ball y ρ)
    (huniq : UniqueInterpolation x' z')
    {F : X → ℝ≥0∞} (hF : Measurable F)
    (hE : ∀ w, ENNReal.ofReal (splittingError D u w) ≤ F w)
    (hT : ∀ w, timeCost (fun q => ENNReal.ofReal (splittingError D u q)) y' w ≤ F w)
    (hreg : ∀ w, F w ≠ ⊤ → RegularRay g y' w)
    (hcost : timeCost F x' z' < ENNReal.ofReal (s^4)) :
    |dist y z ^ 2 - (dist y x ^ 2 + 2*dist x z*(B x-B y) + dist x z ^ 2)| ≤
      triangleCost (8*R)*s + 100*R*ρ := by
  have hR := hρ.trans_le hρR
  have hw {w w' : X} (h : w ∈ closedBall o R) (h' : w' ∈ ball w ρ) :
      dist w' o ≤ 2*R := by
    linarith only [mem_closedBall.mp h,mem_ball.mp h',hρR,dist_triangle w' w o]
  have hclose {w : X} (h : dist w o ≤ 6*R) : |u w-B w| ≤ ρ :=
    huB w (mem_closedBall.mpr (by linarith))
  have ax := hw hx hx'
  have ay := hw hy hy'
  have az := hw hz hz'
  have ux := hclose (w := x') (by linarith)
  have uy := hclose (w := y') (by linarith)
  have uz := hclose (w := z') (by linarith)
  refine triangle_perturb hρ hρR hx hy hz hx' hy' hz' hB ux uy ?_
  have hd' : dist x' z' ≤ 4*R := by
    linarith only [ax,az,dist_triangle x' o z',dist_comm o z']
  have hend : dist x' z' - (u z' - u x') ≤ s^2 := by
    linarith only [hcal,hρs,abs_le.mp (close_distance hx' hz'),
      abs_le.mp (close_height hB hx' ux),abs_le.mp (close_height hB hz' uz)]
  obtain ⟨γ,hγ⟩ := smoothSegment_of_complete hc hd x' z'
  have hwγ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : dist (γ t) o ≤ 6*R := by
    have hl := (hγ.legs t ht).1.trans_le (mul_le_of_le_one_left dist_nonneg ht.2)
    linarith only [hl,hd',ax,dist_triangle (γ t) x' o,dist_comm (γ t) x']
  have hρs' : ρ ≤ s^2 := by linarith only [hρs,hρ]
  have hlin := hγ.height_linear hB hend (ux.trans hρs') (uz.trans hρs')
    (fun t ht => (hclose (hwγ t ht)).trans hρs')
  refine triangle_comparison_on_segment D hc hd hu hγ huniq hs hs₁ (by linarith)
    ?_ hend hlin hF hE hT hreg hcost
  intro t ht
  linarith only [hwγ t ht, ay, dist_triangle y' o (γ t),dist_comm o (γ t)]

omit [ConnectedSpace X] in
theorem lintegral_of_average_bound [ProperSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {o : X} {R δ : ℝ} (hδ : 0 < δ) {f : X → ℝ} (hf : Continuous f) (hn : ∀ z, 0 ≤ f z)
    (hi : (∫ z in ball o R, f z ∂μ) ≤ δ * μ.real (ball o R)) :
    (∫⁻ z in ball o R, ENNReal.ofReal (f z) ∂μ) ≤ ENNReal.ofReal δ * μ (ball o R) := by
  have hint : IntegrableOn f (ball o R) μ :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall o R)).mono_set ball_subset_closedBall
  have h := ENNReal.ofReal_le_ofReal hi
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hn),ENNReal.ofReal_mul hδ.le,
    Measure.real,ENNReal.ofReal_toReal measure_ball_lt_top.ne] at h
  exact h

/-- Every pair calibrated by a pole admits the comparison, uniformly over
the third vertex. The normalization of the volume plays no role. -/
theorem uniform_calibrated_triangle (m : ℕ) (hm : 0 < m) (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) :
    ∃ δ T : ℝ, 0 < δ ∧ 0 < T ∧
      ∀ {X : Type*} [MetricSpace X] {k : ℝ} (_M : RicciModel m k X), k ≤ δ →
      ∀ a b o : X, T ≤ dist a o → T ≤ dist b o → excess a b o < δ →
        let B := fun z => dist o a - dist z a
        ∀ x ∈ closedBall o R, ∀ z ∈ closedBall o R, B z - B x = dist x z →
        ∀ y ∈ closedBall o R,
          |dist y z ^ 2 - (dist y x ^ 2 + 2*dist x z*(B x-B y) + dist x z ^ 2)| ≤ ε := by
  obtain ⟨s,ρ,hs,hs₁,hρ,hρR,hρs,hε'⟩ := choose_triangle_scales hR hε
  obtain ⟨τ,hτ,Hsel⟩ := select_triangle m (R := 2*R) hρ (by linarith) (pow_pos hs 4)
  let S := 3*(3*(2*R))
  have hS : 0 < S := by unfold S; positivity
  obtain ⟨δ,T,hδ,hT,H⟩ := uniform_harmonic_energy m hm S (min ρ τ) hS (lt_min hρ hτ)
  refine ⟨min 1 δ,T,lt_min zero_lt_one hδ,hT,?_⟩
  intro X _ k M hk a b o ha hb he
  let _ := M.connected
  let _ := M.charts
  let _ := M.smooth
  let _ : ProperSpace X := M.proper
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  obtain ⟨u,hu,_,_,hclose,_,herr⟩ := H M (hk.trans (min_le_right _ _)) a b o ha hb
    (he.trans_le (min_le_right _ _))
  have hf := continuous_splittingError M.D hu
  have hi := lintegral_of_average_bound hτ hf (splittingError_nonneg M.D u)
    (herr.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) measureReal_nonneg))
  have hsel := Hsel M.D M.complete M.intrinsic M.nonneg (hk.trans (min_le_left _ _)) M.ricci
    (ENNReal.continuous_ofReal.comp hf) hi
  rw [show 2*R/2 = R by ring] at hsel
  intro B x hx z hz hcal y hy
  obtain ⟨x',hx',z',hz',y',hy',F,huniq,hF,hE,hT',hreg,hcost⟩ := hsel x z y hx hz hy
  exact (calibrated_triangle_of_selection M.D M.complete M.intrinsic hs hs₁ hρ hρR hρs hu
    (height_lipschitz a (dist o a)) (fun w hw => (hclose w hw).le.trans (min_le_left _ _))
    hx hz hy hcal hx' hz' hy' huniq hF hE hT' hreg hcost).trans hε'

end CheegerColding
