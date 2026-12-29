import CheegerColding.BlowDownHaar
import CheegerColding.MeasureClass
import CheegerColding.AlmostEverywhereLines

/-!
# Renormalized volume at a Euclidean pointed limit

The Euclidean limit may have any dimension, including zero. Every Borel
return system gives the same limit for the full sequence. The source
curvature parameters may tend to zero through positive values.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding.BlowDown

open PoincareMT RiemannianMetric

variable {m j : ℕ} {k : ℕ → ℝ}
    {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] {p : ∀ i, X i} {L : PointedLimit (0 : Flat j) X p}

/-- Lebesgue measure divided by the mass of the unit ball. -/
def unitVolume (j : ℕ) : Measure (Flat j) :=
  (volume (ball (0 : Flat j) 1))⁻¹ • volume

instance unitVolume_regular (j : ℕ) : (unitVolume j).Regular :=
  Measure.Regular.smul (ENNReal.inv_ne_top.mpr
    (isOpen_ball.measure_ne_zero _ (nonempty_ball.mpr zero_lt_one)))

theorem unitVolume_ball (y : Flat j) {R : ℝ} (hR : 0 < R) :
    (unitVolume j).real (ball y R) = R^j := by
  have hp : volume (ball (0 : Flat j) 1) ≠ 0 :=
    isOpen_ball.measure_ne_zero _ (nonempty_ball.mpr zero_lt_one)
  have ht : volume (ball (0 : Flat j) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [unitVolume,Measure.real,Measure.smul_apply,smul_eq_mul,
    Measure.addHaar_ball_of_pos volume y hR,finrank_euclideanSpace_fin,mul_left_comm,
    ENNReal.inv_mul_cancel hp ht,mul_one,ENNReal.toReal_ofReal (pow_nonneg hR.le _)]

/-- The identification uses radial comparison on compact sets and
normalization at the unit ball. No volume noncollapse is needed. -/
theorem renormalized_eq (M : ∀ i, RicciModel m (k i) (X i)) (hk : Tendsto k atTop (𝓝 0))
    {μ : Measure (Flat j)} (H : MeasuredLimit L (fun i => (M i).normalizedVolume (p i)) μ) :
    μ = unitVolume j := by
  let _ := H.regular
  let _ : ∀ i, ProperSpace (X i) := fun i => (M i).proper
  obtain ⟨K,hK⟩ := hk.bddAbove_range
  refine normalized_euclidean (n := m+1) ?_ (H.normalized_unit M (K := K) (fun i => hK (mem_range_self i)))
  exact H.radial_contraction hk (Eventually.of_forall fun i => (M i).radial_comparison.smul _)

/-- Weak convergence of renormalized volumes against compactly supported
continuous tests, for every Borel return system. -/
theorem renormalized_convergence (M : ∀ i, RicciModel m (k i) (X i))
    (hk : Tendsto k atTop (𝓝 0)) (A : L.BorelInverse) :
    VagueLimit (A.push (fun i => (M i).normalizedVolume (p i))) (unitVolume j) := by
  let _ : ∀ i, ProperSpace (X i) := fun i => (M i).proper
  obtain ⟨K,hK⟩ := hk.bddAbove_range
  let V := modelVolume (m+1) (K^2)
  have hp (r : ℝ) (hr : 0 < r) : 0 < V r := modelVolume_pos (by omega) (sq_nonneg K) hr
  intro f
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨ψ,_,hj⟩ := strictMono_subseq_of_tendsto_atTop hu
  let g := u ∘ ψ
  let ν (i : ℕ) := (M (g i)).normalizedVolume (p (g i))
  have hb (R : ℝ) (hR : 0 < R) : ∃ C : ℝ, ∀ᶠ i in atTop, (ν i).real (ball (p (g i)) R) ≤ C := by
    refine ⟨V (R+1)/V 1,Eventually.of_forall fun i => ?_⟩
    have h := ((M (g i)).normalized_comparison (hK (mem_range_self _)) (p (g i))).ball_bound
      hp (p (g i)) zero_lt_one (by linarith : 1 ≤ R+1)
    have h₁ : (ν i).real (ball (p (g i)) 1) = 1 := by
      rw [Measure.real,show ν i (ball (p (g i)) 1) = 1 from (M (g i)).normalizedVolume_unit _,
        ENNReal.toReal_one]
    change (ν i).real _ ≤ V (R+1)/V 1 * (ν i).real (ball (p (g i)) 1) at h
    rw [h₁,mul_one] at h
    exact (measureReal_mono (ball_subset_ball (lt_add_one R).le) measure_ball_lt_top.ne).trans h
  obtain ⟨σ,μ,hσ,hμ,hv⟩ := (A.subseq hj).exists_vague_subsequence ν hb
  have H : MeasuredLimit (L.subseq (hj.comp hσ)) (fun i => ν (σ i)) μ :=
    ⟨A.subseq (hj.comp hσ),hμ,hv⟩
  have he := renormalized_eq (fun i => M (g (σ i))) (hk.comp (hj.comp hσ).tendsto_atTop) H
  subst μ
  exact ⟨ψ ∘ σ,hv f⟩

/-- The ball version allows both comparison centers and radii to vary. -/
theorem renormalized_moving_mass (L : PointedLimit (0 : Flat j) X p)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : Tendsto k atTop (𝓝 0))
    (z : Flat j) (q : ∀ i, X i) (hq : Tendsto (fun i => dist (q i) (L.sample i z)) atTop (𝓝 0))
    {R : ℝ} (hR : 0 < R) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 R)) :
    Tendsto (fun i => (M i).volume.real (ball (q i) (s i)) /
      (M i).volume.real (ball (p i) 1)) atTop (𝓝 (R^j)) ∧
    Tendsto (fun i => (M i).volume.real (closedBall (q i) (s i)) /
      (M i).volume.real (ball (p i) 1)) atTop (𝓝 (R^j)) := by
  let _ : ∀ i, ProperSpace (X i) := fun i => (M i).proper
  obtain ⟨K,hK⟩ := hk.bddAbove_range
  obtain ⟨A⟩ := L.exists_borelInverse
  have H : MeasuredLimit L (fun i => (M i).normalizedVolume (p i)) (unitVolume j) :=
    ⟨A,inferInstance,renormalized_convergence M hk A⟩
  simpa only [RicciModel.normalizedVolume_real,unitVolume_ball z hR] using
    H.ball_volume_tendsto (continuous_modelVolume (m+1) (K^2))
      (fun _ hr => modelVolume_pos (by omega) (sq_nonneg K) hr)
      (Eventually.of_forall fun i => (M i).normalized_comparison (hK (mem_range_self i)) (p i))
      z q hq hR s hs

end CheegerColding.BlowDown
