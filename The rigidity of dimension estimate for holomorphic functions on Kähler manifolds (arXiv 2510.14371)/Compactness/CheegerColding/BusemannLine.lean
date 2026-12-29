import CheegerColding.Busemann
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Ultrafilter
import Mathlib.Tactic.Choose

/-!
# Calibrated lines

In a proper geodesic space we obtain calibrated rays by compactness of
products of closed balls. When the two heights are opposite, forward and
backward rays concatenate to a line through any prescribed point.
-/

noncomputable section
set_option autoImplicit false

namespace CheegerColding

open Filter Metric Set
open scoped Topology

variable {X : Type*} [MetricSpace X] {γ : ℝ → X}

/-- Arc-length parametrization, including the case of coincident endpoints. -/
theorem HasSegments.unit_speed (hs : HasSegments X) (x y : X) :
    ∃ σ : ℝ → X, σ 0 = x ∧ σ (dist x y) = y ∧
      ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), dist (σ s) (σ t) = dist s t := by
  by_cases h : x = y
  · subst y
    refine ⟨fun _ => x, rfl, rfl, ?_⟩
    simp
  have hl := dist_pos.mpr h
  obtain ⟨σ, h0, h1, hd⟩ := hs x y
  refine ⟨fun t => σ (t / dist x y), by simp only [zero_div, h0],
    by simp only [div_self hl.ne', h1], ?_⟩
  have hi (s : ℝ) (h : s ∈ Icc 0 (dist x y)) :
      s / dist x y ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg h.1 hl.le, (div_le_one hl).mpr h.2⟩
  intro s hs t ht
  rw [hd _ (hi s hs) _ (hi t ht), Real.dist_eq, ← sub_div, abs_div, abs_of_pos hl,
    div_mul_cancel₀ _ hl.ne', Real.dist_eq]

/-- At any starting point the forward height admits a unit-speed calibrated ray. -/
theorem calibrated_ray [ProperSpace X] (hs : HasSegments X) (hγ : Isometry γ) (x : X) :
    ∃ c : ℝ → X, c 0 = x ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (c s) (c t) = dist s t) ∧
      ∀ s : ℝ, 0 ≤ s → busemann γ (c s) = busemann γ x + s := by
  choose σ h0 h1 hd using fun t : ℝ => hs.unit_speed x (γ t)
  let u (t s : ℝ) := if s ∈ Icc 0 (dist x (γ t)) then σ t s else x
  have hstart (t : ℝ) : u t 0 = x := by
    unfold u
    rw [if_pos (mem_Icc.mpr ⟨le_rfl, dist_nonneg⟩), h0]
  have hbound (t s : ℝ) : u t s ∈ closedBall x |s| := by
    apply mem_closedBall.mpr
    by_cases h : s ∈ Icc 0 (dist x (γ t))
    · have he := hd t s h 0 ⟨le_rfl, dist_nonneg⟩
      rw [h0, Real.dist_eq, sub_zero] at he
      unfold u
      rw [if_pos h, he]
    · unfold u
      rw [if_neg h, dist_self]
      exact abs_nonneg _
  have hK := isCompact_univ_pi (fun s : ℝ => isCompact_closedBall x |s|)
  obtain ⟨c, _, hc⟩ := hK.exists_mapClusterPt (f := atTop) (u := u) (by
    apply le_principal_iff.mpr
    change ∀ᶠ t : ℝ in atTop, ∀ s ∈ (univ : Set ℝ), u t s ∈ closedBall x |s|
    exact Eventually.of_forall fun t s _ => hbound t s)
  obtain ⟨U, hU, htend⟩ := mapClusterPt_iff_ultrafilter.mp hc
  have hv := tendsto_pi_nhds.mp htend
  have hin (s : ℝ) (hs : 0 ≤ s) :
      ∀ᶠ t in (U : Filter ℝ), s ∈ Icc 0 (dist x (γ t)) := by
    apply Eventually.filter_mono hU
    filter_upwards [eventually_ge_atTop (s + busemann γ x)] with t ht
    exact ⟨hs, by linarith only [ht, le_busemann hγ x t]⟩
  have hcenter : c 0 = x :=
    tendsto_nhds_unique (hv 0)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun t => (hstart t).symm))
  have hiso (s r : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ r) : dist (c s) (c r) = dist s r := by
    refine tendsto_nhds_unique ((hv s).dist (hv r)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hin s hs, hin r hr] with t hs' hr'
    unfold u
    rw [if_pos hs', if_pos hr', hd t _ hs' _ hr']
  refine ⟨c, hcenter, hiso, ?_⟩
  intro s hs
  apply le_antisymm
  · have hb := (busemann_lipschitz hγ).dist_le_mul (c s) (c 0)
    rw [NNReal.coe_one, one_mul, hiso s 0 hs le_rfl, hcenter, Real.dist_eq,
      Real.dist_eq, sub_zero, abs_of_nonneg hs] at hb
    linarith only [(abs_le.mp hb).2]
  · apply le_of_tendsto_of_tendsto (((tendsto_busemann hγ x).mono_left hU).add_const s)
      (((busemann_lipschitz hγ).continuous.tendsto _).comp (hv s))
    filter_upwards [hin s hs] with t hs'
    change t - dist x (γ t) + s ≤ busemann γ (u t s)
    have he := hd t s hs' (dist x (γ t)) ⟨dist_nonneg, le_rfl⟩
    rw [h1, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs'.2)] at he
    unfold u
    rw [if_pos hs']
    linarith only [he, le_busemann hγ (σ t s) t]

/-- Opposite forward and backward Busemann heights give a complete
calibrated line through every point. -/
theorem calibrated_line [ProperSpace X] (hs : HasSegments X) (hγ : Isometry γ)
    (he : ∀ x, busemann γ x + busemann (reverseLine γ) x = 0) (x : X) :
    ∃ c : ℝ → X, Isometry c ∧ c 0 = x ∧ ∀ t, busemann γ (c t) = busemann γ x + t := by
  obtain ⟨u, hu, du, bu⟩ := calibrated_ray hs hγ x
  obtain ⟨v, hv, dv, bv⟩ := calibrated_ray hs (reverseLine_isometry hγ) x
  let c (t : ℝ) := if 0 ≤ t then u t else v (-t)
  have hpos (t : ℝ) (ht : 0 ≤ t) : c t = u t := if_pos ht
  have hneg (t : ℝ) (ht : t < 0) : c t = v (-t) := if_neg (not_le.mpr ht)
  have hb (t : ℝ) : busemann γ (c t) = busemann γ x + t := by
    rcases le_or_gt 0 t with ht | ht
    · rw [hpos t ht, bu t ht]
    · rw [hneg t ht]
      linarith only [he x, he (v (-t)), bv (-t) (neg_nonneg.mpr ht.le)]
  have hopposite (s t : ℝ) (hs : 0 ≤ s) (ht : t < 0) :
      dist (c s) (c t) = dist s t := by
    have ht' := neg_nonneg.mpr ht.le
    apply le_antisymm
    · have hu' := du s 0 hs le_rfl
      have hv' := dv 0 (-t) le_rfl ht'
      rw [hu, Real.dist_eq, sub_zero, abs_of_nonneg hs] at hu'
      rw [hv, Real.dist_eq, zero_sub, neg_neg, abs_of_neg ht] at hv'
      rw [hpos s hs, hneg t ht, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (ht.le.trans hs))]
      linarith only [hu', hv', dist_triangle (u s) x (v (-t))]
    · have hl := (busemann_lipschitz hγ).dist_le_mul (c s) (c t)
      rw [NNReal.coe_one, one_mul, hb, hb, Real.dist_eq, add_sub_add_left_eq_sub] at hl
      rwa [Real.dist_eq]
  refine ⟨c, ?_, (hpos 0 le_rfl).trans hu, hb⟩
  apply Isometry.of_dist_eq
  intro s t
  rcases le_or_gt 0 s with hs | hs <;> rcases le_or_gt 0 t with ht | ht
  · rw [hpos s hs, hpos t ht, du s t hs ht]
  · exact hopposite s t hs ht
  · rw [dist_comm (c s), dist_comm s, hopposite t s ht hs]
  · rw [hneg s hs, hneg t ht, dv _ _ (neg_nonneg.mpr hs.le) (neg_nonneg.mpr ht.le),
      Real.dist_eq, Real.dist_eq, neg_sub_neg, abs_sub_comm]

end CheegerColding
