import CheegerColding.PointedLimit
import CheegerColding.Excess
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Lifting a limit line to one sequence of pairs of distant poles

Radii tend to infinity slowly enough to keep the sample distortion
small. Both normalized distance functions and the excess use this
single choice of poles, even when the line misses the base point.
-/

noncomputable section
set_option autoImplicit false
open Filter Set Metric
open scoped Topology
namespace CheegerColding

theorem diagonal_choice (P : ℕ → ℕ → Prop) (hp : ∀ j, ∀ᶠ i in atTop, P i j) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ ∀ᶠ i in atTop, P i (n i) := by
  classical
  refine ⟨fun i => Nat.findGreatest (P i) i, tendsto_atTop.2 ?_, ?_⟩
  · intro j
    filter_upwards [eventually_ge_atTop j, hp j] with i hi h using Nat.le_findGreatest hi h
  · filter_upwards [hp 0] with i hi using Nat.findGreatest_spec (Nat.zero_le i) hi

namespace PointedLimit

variable {Y : Type*} [MetricSpace Y] {o : Y} {X : ℕ → Type*} [∀ i, MetricSpace (X i)]
  {p : ∀ i, X i} (L : PointedLimit o X p) {γ : ℝ → Y}

/-- One sequence of expanding balls with uniform error tending to zero. -/
theorem growing_balls (a : ℝ) (ha : 0 ≤ a) :
    ∃ t e : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto e atTop (𝓝 0) ∧
      (∀ i, 0 ≤ t i) ∧ ∀ᶠ i in atTop,
        ∀ x ∈ closedBall o (t i + a + 1), ∀ y ∈ closedBall o (t i + a + 1),
          |dist (L.sample i x) (L.sample i y) - dist x y| ≤ e i := by
  obtain ⟨n,hn,h⟩ := diagonal_choice (fun (i j : ℕ) =>
    ∀ x ∈ closedBall o (j + a + 1), ∀ y ∈ closedBall o (j + a + 1),
      |dist (L.sample i x) (L.sample i y) - dist x y| ≤ 1 / ((j:ℝ)+1))
    (fun j => L.distortion _ (by positivity) _ (by positivity))
  exact ⟨fun i => n i, fun i => 1/((n i:ℝ)+1), tendsto_natCast_atTop_atTop.comp hn,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hn, fun i => Nat.cast_nonneg _,h⟩

/-- Distance to a sampled moving endpoint recovers the Busemann function. -/
private theorem moving_height (hγ : Isometry γ) {t e : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (he : Tendsto e atTop (𝓝 0))
    (herr : ∀ᶠ i in atTop,
      ∀ y ∈ closedBall o (t i + dist (γ 0) o + 1),
        |dist (L.sample i y) (L.sample i (γ (t i))) - dist y (γ (t i))| ≤ e i) (x : Y) :
    Tendsto (fun i => t i - dist (L.sample i x) (L.sample i (γ (t i)))) atTop
      (𝓝 (busemann γ x)) := by
  have hz : Tendsto (fun i => dist (L.sample i x) (L.sample i (γ (t i))) - dist x (γ (t i)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ he
    filter_upwards [herr,ht.eventually (eventually_ge_atTop (dist x o))] with i hi hix
    exact hi x (mem_closedBall.mpr (by linarith [dist_nonneg (x := γ 0) (y := o)]))
  simpa only [sub_zero] using (((tendsto_busemann hγ x).comp ht).sub hz).congr'
    (show (fun i => t i - dist x (γ (t i)) -
      (dist (L.sample i x) (L.sample i (γ (t i))) - dist x (γ (t i)))) =ᶠ[atTop]
      fun i => t i - dist (L.sample i x) (L.sample i (γ (t i))) by
      filter_upwards with i; ring)

/-- The two moving poles have vanishing excess at the sampled point γ(0).
The construction is metric and makes no curvature assumption. -/
theorem line_poles (hγ : Isometry γ) :
    ∃ (t : ℕ → ℝ) (a b : (i : ℕ) → X i),
      Tendsto t atTop atTop ∧
      Tendsto (fun i => dist (a i) (p i)) atTop atTop ∧
      Tendsto (fun i => dist (b i) (p i)) atTop atTop ∧
      Tendsto (fun i => excess (a i) (b i) (L.sample i (γ 0))) atTop (𝓝 0) ∧
      (∀ x, Tendsto (fun i => t i - dist (L.sample i x) (a i)) atTop (𝓝 (busemann γ x))) ∧
      (∀ x, Tendsto (fun i => t i - dist (L.sample i x) (b i)) atTop
        (𝓝 (busemann (reverseLine γ) x))) := by
  obtain ⟨t,e,ht,he,hpos,h⟩ := L.growing_balls _ (dist_nonneg (x := γ 0) (y := o))
  let a (i : ℕ) := L.sample i (γ (t i))
  let b (i : ℕ) := L.sample i (γ (-t i))
  have hmem (i : ℕ) (s : ℝ) (hs : |s| ≤ t i) : γ s ∈ closedBall o (t i + dist (γ 0) o + 1) := by
    have h₁ := dist_triangle (γ s) (γ 0) o
    rw [hγ.dist_eq,Real.dist_eq,sub_zero] at h₁
    exact mem_closedBall.mpr (by linarith)
  have ha := L.moving_height hγ ht he (h.mono fun i hi y hy =>
    hi y hy _ (hmem i _ (abs_of_nonneg (hpos i)).le))
  have hb := L.moving_height (reverseLine_isometry hγ) ht he (h.mono fun i hi y hy =>
    hi y (by simpa [reverseLine] using hy) _ (hmem i (-t i) (by rw [abs_neg,abs_of_nonneg (hpos i)])))
  have hfar (z : ∀ i, X i) {r : ℝ}
      (hz : Tendsto (fun i => t i - dist (L.sample i o) (z i)) atTop (𝓝 r)) :
      Tendsto (fun i => dist (z i) (p i)) atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [ht.eventually (eventually_ge_atTop (M+r+1)),
      hz.eventually (gt_mem_nhds (lt_add_one r))] with i hi hi'
    change t i - dist (L.sample i o) (z i) < r+1 at hi'
    rw [L.base] at hi'
    rw [dist_comm]
    linarith
  refine ⟨t,a,b,ht,hfar a (ha o),hfar b (hb o),?_,ha,hb⟩
  refine squeeze_zero' (Eventually.of_forall fun i => excess_nonneg _ _ _) ?_
    (show Tendsto (fun i => 3 * e i) atTop (𝓝 0) by simpa using he.const_mul 3)
  filter_upwards [h] with i hi
  have hp := hmem i _ (abs_of_nonneg (hpos i)).le
  have hq := hmem i (-t i) (by rw [abs_neg,abs_of_nonneg (hpos i)])
  have h₀ := hmem i 0 (by simpa using hpos i)
  have h₁ := (abs_le.mp (hi _ hp _ h₀)).2
  have h₂ := (abs_le.mp (hi _ hq _ h₀)).2
  have h₃ := (abs_le.mp (hi _ hp _ hq)).1
  rw [hγ.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg (hpos i)] at h₁
  rw [hγ.dist_eq,Real.dist_eq,sub_zero,abs_neg,abs_of_nonneg (hpos i)] at h₂
  rw [hγ.dist_eq,Real.dist_eq,abs_of_nonneg (by linarith [hpos i] : 0 ≤ t i - -t i)] at h₃
  unfold excess a b
  linarith only [h₁,h₂,h₃]

end PointedLimit
end CheegerColding
