import CheegerColding.PointedLimit
import CheegerColding.ProductApprox
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-!
# Stability of translations under pointed convergence

One first extracts a diagonal sequence satisfying the translation
estimate on expanding balls. The approximate translates remain bounded,
so density and properness yield a limit point. This one point
satisfies the exact squared-distance identity against every test point.
-/

noncomputable section
set_option autoImplicit false

namespace CheegerColding.PointedLimit

open Filter Metric Set
open scoped Topology

variable {Y : Type*} [MetricSpace Y] {o : Y} {X : ℕ → Type*} [∀ i, MetricSpace (X i)]
  {p : ∀ i, X i} (L : PointedLimit o X p)

/-- Restrict a pointed approximation to a subsequence. -/
def subseq {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    PointedLimit o (fun j => X (φ j)) (fun j => p (φ j)) where
  sample j := L.sample (φ j)
  base j := L.base (φ j)
  distortion R hR ε hε := hφ.tendsto_atTop.eventually (L.distortion R hR ε hε)
  dense R hR ε hε := hφ.tendsto_atTop.eventually (L.dense R hR ε hε)

private def tolerance (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private theorem tolerance_pos (k : ℕ) : 0 < tolerance k := by
  unfold tolerance
  positivity

private theorem tolerance_le (k : ℕ) : tolerance k ≤ 1 := by
  unfold tolerance
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))

private theorem tolerance_tendsto : Tendsto tolerance atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- A bounded sequence in the approximating spaces has a subsequence
converging to a point of the proper limit in the sampled-distance sense. -/
theorem exists_convergent_subseq [ProperSpace Y] (z : ∀ i, X i) {R : ℝ} (hR : 0 < R)
    (hz : ∀ᶠ i in atTop, z i ∈ closedBall (p i) R) :
    ∃ (u : Y) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => dist (z (φ k)) (L.sample (φ k) u)) atTop (𝓝 0) := by
  have hR' : 0 < R+1 := by linarith
  obtain ⟨φ, hφ, hk⟩ := extraction_forall_of_eventually fun k =>
    (hz.and (L.dense R hR (tolerance k) (tolerance_pos k))).and
      (L.distortion (R+1) hR' (tolerance k) (tolerance_pos k))
  choose v hv hd using fun k => (hk k).1.2 (z (φ k)) (hk k).1.1
  have hv' (k : ℕ) : v k ∈ closedBall o (R+1) :=
    closedBall_subset_closedBall (add_le_add_right (tolerance_le k) _) (hv k)
  obtain ⟨u, hu, ψ, hψ, hlim⟩ := (isCompact_closedBall o (R+1)).tendsto_subseq hv'
  have hdist : Tendsto (fun k => dist (v (ψ k)) u) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hlim
  have hδ := tolerance_tendsto.comp hψ.tendsto_atTop
  have hbound : Tendsto (fun k => tolerance (ψ k) + (dist (v (ψ k)) u + tolerance (ψ k)))
      atTop (𝓝 0) := by
    simpa only [zero_add, Function.comp_def] using hδ.add (hdist.add hδ)
  refine ⟨u, φ ∘ ψ, hφ.comp hψ, squeeze_zero (fun _ => dist_nonneg) ?_ hbound⟩
  intro k
  have hds := (abs_le.mp ((hk (ψ k)).2 _ (hv' (ψ k)) _ hu)).2
  refine (dist_triangle _ (L.sample (φ (ψ k)) (v (ψ k))) _).trans ?_
  rw [dist_comm (z _)]
  exact add_le_add (hd (ψ k)) (sub_le_iff_le_add'.mp hds)

variable [ProperSpace Y] {B : ∀ i, X i → ℝ} {b : Y → ℝ}

/-- It suffices to translate each sampled point by each fixed amount,
testing the formula only against the samples from a fixed ball. -/
theorem hasTranslations_of_sampled
    (ht : ∀ x : Y, ∀ t : ℝ, ∀ R : ℝ, 0 < R → ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      ∃ u : X i, |B i u - (B i (L.sample i x) + t)| ≤ δ ∧
        ∀ y ∈ closedBall o R, |dist u (L.sample i y)^2 -
          (dist (L.sample i x) (L.sample i y)^2 +
            2*t*(B i (L.sample i x) - B i (L.sample i y)) + t^2)| ≤ δ)
    (hB : ∀ i, LipschitzWith 1 (B i))
    (hb : ∀ y, Tendsto (fun i => B i (L.sample i y)) atTop (𝓝 (b y))) :
    HasTranslations b := by
  intro x t
  let R (k : ℕ) := (k : ℝ) + dist x o + 1
  have hR (k : ℕ) : 0 < R k := by unfold R; positivity
  obtain ⟨φ, hφ, hk⟩ := extraction_forall_of_eventually fun k =>
    ht x t (R k) (hR k) (tolerance k) (tolerance_pos k)
  choose z hz hd using hk
  have hbound : ∀ᶠ k in atTop, z k ∈ closedBall (p (φ k)) (t^2 + dist x o + 3) := by
    have hdist := (L.dist_tendsto x o).comp hφ.tendsto_atTop
    filter_upwards [hdist.eventually (eventually_lt_nhds (lt_add_one (dist x o)))] with k hxo
    have hxx := (abs_le.mp (hd k x (mem_closedBall.mpr (by
      unfold R; linarith only [Nat.cast_nonneg (α := ℝ) k])))).2
    simp only [dist_self, sub_self, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
      zero_add] at hxx
    change dist (L.sample (φ k) x) (L.sample (φ k) o) < dist x o + 1 at hxo
    rw [L.base] at hxo
    apply mem_closedBall.mpr
    apply (dist_triangle _ (L.sample (φ k) x) _).trans
    nlinarith only [hxx, tolerance_le k, hxo, sq_nonneg t,
      sq_nonneg (dist (z k) (L.sample (φ k) x) - 1)]
  obtain ⟨u, ψ, hψ, hzu⟩ := (L.subseq hφ).exists_convergent_subseq z (by positivity) hbound
  let ι := φ ∘ ψ
  have hi : Tendsto ι atTop atTop := (hφ.comp hψ).tendsto_atTop
  change Tendsto (fun k => dist (z (ψ k)) (L.sample (ι k) u)) atTop (𝓝 0) at hzu
  have hδ := tolerance_tendsto.comp hψ.tendsto_atTop
  have hBu : Tendsto (fun k => B (ι k) (z (ψ k))) atTop (𝓝 (b u)) := by
    apply ((hb u).comp hi).congr_dist
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hzu
    rw [dist_comm]
    simpa only [Function.comp_apply, NNReal.coe_one, one_mul] using
      (hB (ι k)).dist_le_mul (z (ψ k)) (L.sample (ι k) u)
  refine ⟨u, ?_, ?_⟩
  · apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    exact le_of_tendsto_of_tendsto (hBu.sub (((hb x).comp hi).add_const t)).abs hδ
      (Eventually.of_forall fun k => hz (ψ k))
  intro y
  have hdy : Tendsto (fun k => dist (z (ψ k)) (L.sample (ι k) y)) atTop (𝓝 (dist u y)) := by
    apply ((L.dist_tendsto u y).comp hi).congr_dist
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hzu
    rw [dist_comm, Real.dist_eq]
    exact abs_dist_sub_le _ _ _
  have hxy := (((L.dist_tendsto x y).comp hi).pow 2).add
    ((((hb x).comp hi).sub ((hb y).comp hi)).const_mul (2*t))
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply le_of_tendsto_of_tendsto ((hdy.pow 2).sub (hxy.add_const (t^2))).abs hδ
  have hnat : Tendsto (fun k => (ψ k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
  filter_upwards [hnat.eventually (eventually_ge_atTop (dist y o))] with k hy
  exact hd (ψ k) y (mem_closedBall.mpr (by unfold R; linarith [dist_nonneg (x := x) (y := o)]))

/-- Arbitrary accuracy on each fixed ball suffices. The required index
may depend on both the radius and the desired tolerance. -/
theorem hasTranslations_of_eventually
    (ht : ∀ R : ℝ, 0 < R → ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      HasApproxTranslations (B i) (p i) R δ)
    (hB : ∀ i, LipschitzWith 1 (B i))
    (hb : ∀ y, Tendsto (fun i => B i (L.sample i y)) atTop (𝓝 (b y))) :
    HasTranslations b := by
  refine L.hasTranslations_of_sampled ?_ hB hb
  intro x t R hR δ hδ
  let S := R + dist x o + |t| + 1
  have hS : 0 < S := by unfold S; positivity
  have hx := dist_nonneg (x := x) (y := o)
  have hat := abs_nonneg t
  filter_upwards [ht S hS δ hδ, L.distortion S hS 1 zero_lt_one] with i hi hd
  have hmem (y : Y) (hy : dist y o + 1 ≤ S) : L.sample i y ∈ closedBall (p i) S := by
    have h := hd y (mem_closedBall.mpr (by linarith only [hy])) o (mem_closedBall_self hS.le)
    rw [L.base] at h
    exact mem_closedBall.mpr (by linarith only [hy, (abs_le.mp h).2])
  obtain ⟨u, hu, hud⟩ := hi _ (hmem x (by unfold S; linarith)) t (by unfold S; linarith)
  refine ⟨u, hu, ?_⟩
  intro y hy
  apply hud
  exact closedBall_subset_closedBall (by linarith : S ≤ 2*S)
    (hmem y (by unfold S; linarith [mem_closedBall.mp hy]))

/-- Sequence form with a common vanishing error for all fixed radii. -/
theorem hasTranslations {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (ht : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop, HasApproxTranslations (B i) (p i) R (ε i))
    (hB : ∀ i, LipschitzWith 1 (B i))
    (hb : ∀ y, Tendsto (fun i => B i (L.sample i y)) atTop (𝓝 (b y))) :
    HasTranslations b := by
  refine L.hasTranslations_of_eventually ?_ hB hb
  intro R hR δ hδ
  filter_upwards [ht R hR, hε.eventually (eventually_lt_nhds hδ)] with i hi hiδ
  intro x hx t ht
  obtain ⟨u, hu, hd⟩ := hi x hx t ht
  exact ⟨u, hu.trans hiδ.le, fun y hy => (hd y hy).trans hiδ.le⟩

theorem pointed_splitting_of_eventually
    (ht : ∀ R : ℝ, 0 < R → ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      HasApproxTranslations (B i) (p i) R δ)
    (hB : ∀ i, LipschitzWith 1 (B i))
    (hb : ∀ y, Tendsto (fun i => B i (L.sample i y)) atTop (𝓝 (b y))) :
    ∃ e : Y ≃ᵢ WithLp 2 (ℝ × ZeroLevel b), (∀ y, (e y).fst = b y) ∧
      ∀ z : ZeroLevel b, e z.val = WithLp.toLp 2 (0,z) :=
  pointed_splitting_of_translations (L.hasTranslations_of_eventually ht hB hb)

theorem pointed_splitting {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (ht : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop, HasApproxTranslations (B i) (p i) R (ε i))
    (hB : ∀ i, LipschitzWith 1 (B i))
    (hb : ∀ y, Tendsto (fun i => B i (L.sample i y)) atTop (𝓝 (b y))) :
    ∃ e : Y ≃ᵢ WithLp 2 (ℝ × ZeroLevel b), (∀ y, (e y).fst = b y) ∧
      ∀ z : ZeroLevel b, e z.val = WithLp.toLp 2 (0,z) :=
  pointed_splitting_of_translations (L.hasTranslations hε ht hB hb)

end CheegerColding.PointedLimit
