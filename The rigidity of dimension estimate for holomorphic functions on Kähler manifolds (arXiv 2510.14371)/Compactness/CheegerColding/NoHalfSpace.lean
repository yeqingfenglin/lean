import CheegerColding.CapObstruction
import CheegerColding.CodimensionOne

/-!
# Exclusion of a half-space as a pointed Ricci limit

Moving the center deep into the half-space produces an ordinary
Euclidean limit. The simple harmonic center on the unit scale and
the continuous map on the large scale agree up to small error.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric
open scoped Manifold ContDiff

variable {m : ℕ} {k : ℕ → ℝ} {X : ℕ → Type*}
  [∀ i, MetricSpace (X i)] {p : ∀ i, X i}

local notation "E" => EuclideanSpace ℝ (Fin (m+1))

theorem PointedLimit.no_capped_sequence [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (L : PointedLimit (0:E) X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : Tendsto k atTop (𝓝 0))
    {d : ℕ → ℝ} (hd : ∀ i, 2 ≤ d i)
    (hh : ∀ i, ∃ F : X i → E, CappedMap (p i) (d i) (L.sample i) F) : False := by
  obtain ⟨A⟩ := L.exists_borelInverse
  have he : (0:ℝ) < 1/256 := by norm_num
  obtain ⟨i,⟨U,hU,hU'⟩,hr,ht⟩ := ((A.simple_map hm M hk he).and
    ((A.grows.eventually (eventually_ge_atTop 1)).and (A.tracks 1 zero_lt_one _ he))).exists
  let _ := (M i).charts
  let _ := (M i).smooth
  let _ := (M i).proper
  obtain ⟨F,hF⟩ := hh i
  apply hF.no_simple_center (hd i) (L.base i) hU
  intro x hx
  have hxr := ball_subset_closedBall (ball_subset_ball
    (show (1:ℝ)/2 ≤ A.radius i by linarith) hx)
  have hx' := ball_subset_closedBall (ball_subset_ball
    (show (1:ℝ)/2 ≤ 2*d i by linarith [hd i]) hx)
  have hy := ht x hxr 0 (mem_closedBall_self zero_le_one)
  rw [L.base] at hy
  have hm' : A.pull i x ∈ closedBall (0:E) 1 :=
    mem_closedBall.mpr (by linarith only [(abs_le.mp hy).2,mem_ball.mp hx])
  have hs := ht x hxr (A.pull i x) hm'
  rw [dist_self] at hs
  have hf := (hF.2 x hx').2.2 _ hm'
  have hu := hU' x (ball_subset_ball (by norm_num) hx)
  linarith only [hu,hf,(abs_le.mp hs).1,dist_triangle_right (U x) (F x) (A.pull i x)]

theorem PointedLimit.no_half_space (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : Tendsto k atTop (𝓝 0))
    {o : HalfSpace m} (L : PointedLimit o X p) : False := by
  let d (i : ℕ) := (i:ℝ) + 2
  have hd (i : ℕ) : 2 ≤ d i := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have ht : Tendsto d atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
      tendsto_natCast_atTop_atTop
  obtain ⟨n,hn,q,P,hP⟩ := HalfSpace.diagonal_capped L hd ht
  let _ : ∀ i, MeasurableSpace (X i) := fun i => borel (X i)
  let _ : ∀ i, BorelSpace (X i) := fun _ => ⟨rfl⟩
  exact P.no_capped_sequence hm (fun i => M (n i)) (hk.comp hn) hd hP

end CheegerColding