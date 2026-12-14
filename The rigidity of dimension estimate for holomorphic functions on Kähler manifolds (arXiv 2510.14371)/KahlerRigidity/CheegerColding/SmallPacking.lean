import KahlerRigidity.CheegerColding.RicciTransport
import PoincareLib.Geometry.Riemannian.Comparison.Volume.CenterDensity

/-!
# Fine coverings controlled by Riemannian volume

At a fixed center the volume density tends to the Euclidean value.
A smaller ball around a nearby center contains a common ball at a fixed
scale. Bishop–Gromov propagates the resulting bound to every finer scale.
Compactness makes the scale uniform on a prescribed closed ball. Only the
scale threshold depends on that ball, not the volume constant.
-/

noncomputable section
set_option autoImplicit false

namespace KahlerRigidity.CheegerColding

open MeasureTheory Metric Filter PoincareMT Set
open scoped Topology Manifold ContDiff ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {m n : ℕ} {μ : Measure X}

/-- Greedy packing of disjoint half-radius balls, each of mass at least `a`. -/
private theorem fine_net (p : X) {R r a : ℝ} (hr : 0 < r) (hrR : r < R)
    (ha : 0 < a) (hf : ∀ x t, 0 < t → μ (ball x t) ≠ ⊤)
    (hl : ∀ z ∈ closedBall p R, a ≤ μ.real (ball z (r/2))) :
    ∃ S : Finset X, (∀ z ∈ S, z ∈ closedBall p R) ∧
      (∀ y ∈ closedBall p R, ∃ z ∈ S, dist y z ≤ r) ∧
      (S.card : ℝ) * a ≤ μ.real (ball p (2*R)) := by
  classical
  let U := ball p (2*R)
  let B := fun z : X => ball z (r/2)
  have hb (S : Finset X) (hs : ∀ z ∈ S, z ∈ closedBall p R)
      (hd : (S : Set X).PairwiseDisjoint B) :
      (S.card : ℝ) * a ≤ μ.real U := by
    have hsub : (⋃ z ∈ S, B z) ⊆ U := by
      refine iUnion₂_subset fun z hz => ball_subset_ball' ?_
      linarith only [hr, hrR, mem_closedBall.mp (hs z hz)]
    calc
      (S.card : ℝ) * a = ∑ _z ∈ S, a := by simp
      _ ≤ ∑ z ∈ S, μ.real (B z) := Finset.sum_le_sum fun z hz => hl z (hs z hz)
      _ = μ.real (⋃ z ∈ S, B z) := (measureReal_biUnion_finset hd
        (fun _ _ => measurableSet_ball) (fun z _ => hf z _ (half_pos hr))).symm
      _ ≤ μ.real U := measureReal_mono hsub (hf p _ (by linarith))
  by_contra h
  have hsep (N : ℕ) : ∃ S : Finset X, S.card = N ∧
      (∀ z ∈ S, z ∈ closedBall p R) ∧ (S : Set X).PairwiseDisjoint B := by
    induction N with
    | zero => exact ⟨∅, by simp⟩
    | succ N ih =>
      obtain ⟨S, hc, hs, hd⟩ := ih
      have hfail : ¬∀ y ∈ closedBall p R, ∃ z ∈ S, dist y z ≤ r :=
        fun he => h ⟨S, hs, he, hb S hs hd⟩
      push Not at hfail
      obtain ⟨y, hy, hy'⟩ := hfail
      have hn : y ∉ S := fun e => (hy' y e).not_ge (by simp [hr.le])
      refine ⟨insert y S, by rw [Finset.card_insert_of_notMem hn, hc], ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hy
        exact hs z hz
      · rw [Finset.coe_insert]
        apply Set.Pairwise.insert hd
        intro z hz _
        have hdis : Disjoint (B y) (B z) :=
          ball_disjoint_ball (by rw [add_halves]; exact (hy' z hz).le)
        exact ⟨hdis, hdis.symm⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (μ.real U / a)
  obtain ⟨S, hc, hs, hd⟩ := hsep N
  exact (div_lt_iff₀ ha |>.mp hN).not_ge (hc ▸ hb S hs hd)

omit [BorelSpace X] in
/-- Monotonicity of the volume ratio promotes a pointwise bound at some
scale to a uniform bound for all sufficiently small radii on a compact set. -/
theorem uniform_small_ball_lower (bg : ∀ y, BishopGromov μ n y)
    (hf : ∀ x t, 0 < t → μ (ball x t) ≠ ⊤) {b : ℝ}
    (hb : ∀ x, ∃ t : ℝ, 0 < t ∧ b * t^(2*n) ≤ μ.real (ball x t))
    {K : Set X} (hK : IsCompact K) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ → ∀ y ∈ K,
      b / 2^(2*n) * r^(2*n) ≤ μ.real (ball y r) := by
  refine hK.induction_on ?_ ?_ ?_ ?_
  · exact ⟨1, zero_lt_one, by simp⟩
  · rintro s t hst ⟨R,hR,h⟩
    exact ⟨R,hR,fun r hr hrR y hy => h r hr hrR y (hst hy)⟩
  · rintro s t ⟨R,hR,h⟩ ⟨S,hS,h'⟩
    refine ⟨min R S, lt_min hR hS, fun r hr hr' y hy => ?_⟩
    exact hy.elim (h r hr (lt_min_iff.mp hr').1 y) (h' r hr (lt_min_iff.mp hr').2 y)
  · intro x _
    obtain ⟨t, ht, hx⟩ := hb x
    refine ⟨ball x t, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x ht),
      2*t, by positivity, fun r hr hrt y hy => ?_⟩
    have hsub : ball x t ⊆ ball y (2*t) := by
      apply ball_subset_ball'
      rw [dist_comm]
      linarith [mem_ball.mp hy]
    have hlarge := hx.trans (measureReal_mono hsub (hf y _ (by positivity)))
    rw [← le_div_iff₀ (pow_pos hr _)]
    refine le_trans ?_ (bg y hr (by change 0 < 2*t; positivity) hrt.le)
    change b / 2^(2*n) ≤ μ.real (ball y (2*t)) / (2*t)^(2*n)
    rw [le_div_iff₀ (by positivity), mul_pow, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    exact hlarge

variable [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X]
  [IsManifold (𝓡 (m+1)) ∞ X] {g : RiemannianMetric (m+1) X}

/-- Each point has a radius at which the Riemannian density is at least
half the Euclidean density. -/
private theorem one_good_radius (hd : ∀ x y, dist x y = (g.edist x y).toReal) (x : X) :
    ∃ t : ℝ, 0 < t ∧ (RiemannianMetric.euclideanUnitBallVolume (m+1) / 2) *
      t^(m+1) ≤ g.volumeMeasure.real (ball x t) := by
  have h := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
    (g.tendsto_volumeMeasure_ball_div_euclidean x)
  rw [ENNReal.toReal_one] at h
  obtain ⟨t, ht, ht'⟩ := (eventually_mem_nhdsWithin.and
    (h.eventually (lt_mem_nhds (by norm_num : (1 : ℝ)/2 < 1)))).exists
  change 0 < t at ht
  have hp := RiemannianMetric.euclideanUnitBallVolume_pos (m+1)
  refine ⟨t, ht, ?_⟩
  rw [metric_ball_eq_intrinsic hd, measureReal_def]
  simp only [Function.comp_apply, ENNReal.toReal_div, ENNReal.toReal_ofReal
    (mul_pos hp (pow_pos ht (m+1))).le] at ht'
  have hh := (lt_div_iff₀ (mul_pos hp (pow_pos ht (m+1)))).mp ht'
  linarith only [hh]

/-- The packing constant is independent of both the large radius and
the mesh. The mesh threshold may depend on the chosen large ball. -/
theorem small_packing (D : LeviCivitaData g) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hric : ∀ x, ∀ v : TangentSpace (𝓡 (m+1)) x, 0 ≤ D.ricci x v v) (p : X) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 0 < R → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r < r₀ → ∃ S : Finset X, (∀ z ∈ S, z ∈ closedBall p R) ∧
      (∀ y ∈ closedBall p R, ∃ z ∈ S, dist y z ≤ r) ∧
      (S.card : ℝ) * c * r^(m+1) ≤ (g.volumeMeasure (ball p (2*R))).toReal := by
  let b := RiemannianMetric.euclideanUnitBallVolume (m+1) / 2
  have hb : 0 < b := half_pos (RiemannianMetric.euclideanUnitBallVolume_pos _)
  have hf := volume_ball_ne_top hc hd
  have bg := (measureContraction_of_ricci D (Nat.succ_pos m) hdim hc hd hric).bishopGromov hf
  have hpoint (x : X) : ∃ t : ℝ, 0 < t ∧ b * t^(2*n) ≤ g.volumeMeasure.real (ball x t) := by
    rw [← hdim]
    exact one_good_radius hd x
  let : ProperSpace X := Liu.proper_of_complete hc hd
  let c := b / 2^(2*n) / 2^(2*n)
  have hpos : 0 < c := by unfold c; positivity
  refine ⟨c, hpos, fun R hR => ?_⟩
  obtain ⟨t, ht, hl⟩ := uniform_small_ball_lower bg hf hpoint (isCompact_closedBall p R)
  refine ⟨min R t, lt_min hR ht, fun r hr hr' => ?_⟩
  obtain ⟨hrR, hrt⟩ := lt_min_iff.mp hr'
  have hlower (y : X) (hy : y ∈ closedBall p R) :
      c * r^(m+1) ≤ g.volumeMeasure.real (ball y (r/2)) := by
    refine le_trans ?_ (hl _ (half_pos hr) ((half_lt_self hr).trans hrt) y hy)
    rw [hdim, div_pow]
    unfold c
    exact le_of_eq (by ring)
  obtain ⟨S, hs, hcover, hcard⟩ := fine_net p hr hrR (mul_pos hpos (pow_pos hr _)) hf hlower
  exact ⟨S, hs, hcover, by rw [mul_assoc]; exact hcard⟩

end KahlerRigidity.CheegerColding
