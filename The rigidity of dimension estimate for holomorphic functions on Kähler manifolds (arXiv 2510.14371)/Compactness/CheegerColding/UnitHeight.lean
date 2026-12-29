import CheegerColding.EuclideanPoles
import CheegerColding.UniformEnergy

/-!
# Harmonic replacements in prescribed Euclidean directions

The approximations have a common Lipschitz constant on the larger
ball. Both squared errors are small in average on the inner ball,
with a tolerance fixed before the index of the smooth source.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate

section Source
variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

structure UnitHeight (D : LeviCivitaData g) (o : X) (δ : ℝ) (f u : X → ℝ) : Prop where
  smooth : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ u
  compact : HasCompactSupport u
  harmonic : ∀ x ∈ ball o 10, D.laplacian u x = 0
  close : ∀ x ∈ ball o 10, |u x - f x| ≤ δ
  lip : ∀ x ∈ ball o 10, g.tangentNorm x (D.gradient u x) ≤ harmonicLip m
  error : (∫ x in ball o 5, splittingError D u x ∂g.volumeMeasure) ≤
    δ^2 * g.volumeMeasure.real (ball o 5)

end Source

variable {m : ℕ} {k : ℕ → ℝ} {δ : ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, BorelSpace (X i)] {p : ∀ i, X i} {L : PointedLimit (0:V) X p}

private theorem height_tolerance (m : ℕ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ/2 ∧ ε * growthConstant (m+1) 1 10 5 ≤ δ^2 := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hh := ht.mul_const (growthConstant (m+1) 1 10 5)
  rw [zero_mul] at hh
  obtain ⟨ε,hε,ha,hb⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((ht.eventually (gt_mem_nhds (half_pos hδ))).and
      (hh.eventually (gt_mem_nhds (sq_pos_of_pos hδ))))).exists
  exact ⟨ε,hε,ha.le,hb.le⟩

theorem PointedLimit.BorelInverse.unit_height (A : L.BorelInverse) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : Tendsto k atTop (𝓝 0))
    {v : V} (hv : ‖v‖ = 1) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, letI := (M i).charts
                   letI := (M i).smooth
                   ∃ u : X i → ℝ, UnitHeight (M i).D (p i) δ (fun y => inner ℝ (A.pull i y) v) u := by
  obtain ⟨ε,hε,ha,hb⟩ := height_tolerance m hδ
  obtain ⟨η,T,hη,hT,H⟩ := uniform_harmonic_energy m hm 10 ε (by norm_num) hε
  filter_upwards [A.linear_poles hv (by norm_num : (0:ℝ) < 10) (half_pos hδ) hη hT,
    hk.eventually (gt_mem_nhds hη),hk.eventually (gt_mem_nhds zero_lt_one)]
    with i hp hi hki
  let _ := (M i).connected
  let _ := (M i).charts
  let _ := (M i).smooth
  let _ := (M i).proper
  obtain ⟨a,b,h₁,h₂,he,h₃⟩ := hp
  obtain ⟨u,hu,hc,hh,hclose,hl,herr⟩ := H (M i) hi.le a b (p i) h₁ h₂ he
  refine ⟨u,hu,hc,fun x hx => hh x (ball_subset_closedBall hx),?_,
    fun x hx => hl x (ball_subset_closedBall hx),?_⟩
  · intro x hx
    have h := abs_sub_le (u x) (dist (p i) a - dist x a) (inner ℝ (A.pull i x) v)
    exact h.trans ((add_le_add ((hclose x (ball_subset_closedBall hx)).le.trans ha)
      (h₃ x (ball_subset_closedBall hx)).le).trans_eq (add_halves _))
  let μ := (M i).g.volumeMeasure
  have hi' : IntegrableOn (splittingError (M i).D u) (ball (p i) 10) μ :=
    ((continuous_splittingError (M i).D hu).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hvol := real_ball_growth (M i).D (M i).complete (M i).intrinsic (M i).nonneg hki.le
    (M i).ricci (p i) (by norm_num : (0:ℝ) < 5) (by norm_num : (5:ℝ) ≤ 10)
  refine (setIntegral_mono_set hi' (Eventually.of_forall fun _ => splittingError_nonneg _ _ _)
    (Eventually.of_forall fun _ hx => ball_subset_ball (by norm_num : (5:ℝ) ≤ 10) hx)).trans ?_
  refine herr.trans ((mul_le_mul_of_nonneg_left hvol hε.le).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb measureReal_nonneg

end CheegerColding
