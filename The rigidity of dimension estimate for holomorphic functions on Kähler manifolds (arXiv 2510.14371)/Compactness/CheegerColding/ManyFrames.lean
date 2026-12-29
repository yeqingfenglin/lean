import CheegerColding.LimitPoleEstimate
import CheegerColding.DistanceFrame

/-!
# Existence of accurate frames on most of a sequence of shrinking balls
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

universe u
variable {m : ℕ} {k : ℕ → ℝ} {K : ℝ}
    {X : ℕ → Type u} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {o z : Y} {μ : Measure Y} {L : PointedLimit o X p}
    {w : ℕ → ℝ≥0∞} {ε : ℝ} {j : ℕ}

theorem TangentAt.many_distance_frames (A : TangentAt z (0 : EuclideanSpace ℝ (Fin j)))
    (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (hw : ∀ i, w i ≠ ⊤) (H : MeasuredLimit L (fun i => w i • (M i).volume) μ)
    (h : CompactRadialComparison (m+1) K μ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ F : DistanceFrame j Y,
      μ {x | x ∈ ball z (1/32*(A.scale i).val) ∧ ¬F.Accurate ε x} ≤
        ENNReal.ofReal (1/2) * μ (ball z (1/32*(A.scale i).val)) := by
  let _ := H.regular
  obtain ⟨q,hq,hq'⟩ := small_ennreal_factor ((j:ℝ≥0∞)*j) (by finiteness)
    (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨t,ht,hP⟩ := A.pole_estimate hm M hk hw H hε hq
  let e := EuclideanSpace.basisFun (Fin j) ℝ
  let δ (a b : Fin j) : ℝ := if a = b then 1 else 0
  have hd (a b) : inner ℝ (e a) (e b) = δ a b := e.inner_eq_ite a b
  have hd' (a b) : 0 ≤ δ a b := by unfold δ; split <;> norm_num
  choose v c hv hc hc' hc₂ hcv using fun a b =>
    unit_sum_direction (e.norm_eq_one a) (e.norm_eq_one b) (hd a b) (hd' a b)
  let p' (i : ℕ) (b : EuclideanSpace ℝ (Fin j)) := (A.limit.sample i (t • b)).val
  have hfar (b : EuclideanSpace ℝ (Fin j)) (hb : ‖b‖ = 1) :
      ∀ᶠ i in atTop, 1/32*(A.scale i).val ≤ dist (p' i b) z := by
    have ht' : 0 < t := by linarith
    have hs := A.limit.dist_tendsto (t • b) 0
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht',hb,mul_one] at hs
    filter_upwards [hs.eventually (lt_mem_nhds (by linarith : (1:ℝ)/32 < t))] with i hi
    rw [A.limit.base,Rescaling.dist_eq] at hi
    exact ((lt_div_iff₀ (A.scale i).property).mp hi).le
  filter_upwards [eventually_all.mpr fun a => hfar (e a) (e.norm_eq_one a),
    eventually_all.mpr fun a => eventually_all.mpr fun b => hfar (v a b) (hv a b),
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
      hP (e.norm_eq_one a) (e.norm_eq_one b) (hv a b) (hc a b) (hc' a b) (hcv a b)]
      with i hi hi' hi''
  let F : DistanceFrame j Y :=
    ⟨fun a => p' i (e a),fun a b => p' i (v a b),c,hc,hc',hc₂⟩
  refine ⟨F,(F.measure_inaccurate h (mul_pos (by norm_num : (0:ℝ) < 1/16) (A.scale i).property)
    hi hi' hi'').trans ?_⟩
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_left hq'.le _

end CheegerColding
