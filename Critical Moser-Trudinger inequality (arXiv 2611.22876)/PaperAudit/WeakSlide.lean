import WeakBase

/-! Quadratic barriers and cap comparison for uniform limits of approximate
Poisson equations. No differentiability of the limit is used. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open KEBall Filter InnerProductSpace Metric Set
open scoped ContDiff Laplacian Topology RealInnerProductSpace

namespace PaperAudit.Disc.ApproxEquation

variable {e : E 1} {t μ : ℝ} {u : E 1 → ℝ}

private theorem two_le_inf : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) :=
  ENat.natCast_le_of_coe_top_le_withTop le_rfl 2

theorem upper_bound (hu : ApproxEquation μ u) {a : ℝ}
    (ha : ∀ x ∈ unitBall 1, 4 * a ≤ 4 * μ * Real.exp (-u x)) :
    ∀ x ∈ closedUnitBall 1, u x ≤ a * (‖x‖ ^ 2 - 1) := by
  intro z hz
  by_contra! hbad
  let q := fun x : E 1 => ‖x‖ ^ 2 - 1
  let ε := (u z - a * q z) / 4
  have hε : 0 < ε := div_pos (sub_pos.mpr hbad) (by norm_num)
  obtain ⟨p, hp, hclose, hΔ⟩ := hu.approx ε hε
  let w := p - (a - ε) • q
  have hq : ContDiff ℝ ∞ q := (contDiff_norm_sq ℝ).sub contDiff_const
  have haq : ContDiff ℝ ∞ ((a - ε) • q) := hq.const_smul (a - ε)
  have hw : ContDiff ℝ ∞ w := hp.sub haq
  have heq (x : E 1) : w x = p x - (a - ε) * q x := rfl
  have hpos : ε < w z := by
    rw [heq]
    have hqz : -1 ≤ q z := by unfold q; nlinarith [sq_nonneg ‖z‖]
    have herr := mul_le_mul_of_nonneg_left hqz hε.le
    have hgap : 4 * ε = u z - a * q z := by unfold ε; ring
    linarith [(abs_le.mp (hclose z hz)).1]
  obtain ⟨x, hx, hm⟩ := (isCompact_closedBall (0 : E 1) 1).exists_isMaxOn
    ⟨z,hz⟩ hw.continuous.continuousOn
  have hwx := hpos.trans_le (hm hz)
  have hxB : x ∈ unitBall 1 := by
    rw [unitBall, ← closedBall_sdiff_sphere]
    refine ⟨hx, ?_⟩
    intro hs
    have hc := (abs_le.mp (hclose x hx)).2
    rw [hu.boundary x hs, sub_zero] at hc
    simp [heq, q, mem_sphere_zero_iff_norm.mp hs] at hwx
    exact hwx.not_ge hc
  have hloc : IsLocalMax w x := hm.localize.isLocalMax
    (mem_of_superset (isOpen_ball.mem_nhds hxB) ball_subset_closedBall)
  have hL := laplacian_le_at_max hw hloc
  unfold w at hL
  rw [(hp.of_le two_le_inf).contDiffAt.laplacian_sub (haq.of_le two_le_inf).contDiffAt,
    laplacian_smul (a - ε) (hq.of_le two_le_inf).contDiffAt, smul_eq_mul,
    show Δ q x = 4 from BrezisMerle.laplacian_disc_quadratic x] at hL
  linarith [(abs_le.mp (hΔ x hxB)).1, ha x hxB]

theorem barrier (hu : ApproxEquation μ u) :
    ∀ x ∈ closedUnitBall 1, u x ≤ μ * (‖x‖ ^ 2 - 1) := by
  have hμ := hu.positive
  have hneg := hu.upper_bound (a := 0) (fun x _ => by rw [mul_zero]; positivity)
  apply hu.upper_bound
  intro x hx
  have hx' := hneg x (ball_subset_closedBall hx)
  rw [zero_mul] at hx'
  have h := Real.one_le_exp_iff.mpr (neg_nonneg.mpr hx')
  nlinarith

private theorem mirror_closed (he : ‖e‖ = 1) (ht : 0 ≤ t)
    {x : E 1} (hx : x ∈ closedUnitBall 1) (hd : 0 ≤ height e t x) :
    mirror e t x ∈ closedUnitBall 1 := by
  have h := mirror_norm he t x
  rw [closedUnitBall, mem_closedBall_zero_iff] at hx ⊢
  nlinarith [mul_nonneg ht hd, norm_nonneg x]

theorem compare (hu : ApproxEquation μ u) (he : ‖e‖ = 1) (ht : 0 < t)
    (hb : ∀ x ∈ closedUnitBall 1, 0 ≤ height e t x → defect μ u e t x < μ * t) :
    Good u e t := by
  intro z hz hd
  by_contra! hbad
  have hμ := hu.positive
  let ε := min ((u (mirror e t z) - u z) / 8) (μ * t / 4)
  have hε : 0 < ε := lt_min (div_pos (sub_pos.mpr hbad) (by norm_num)) (by positivity)
  have hgap : ε ≤ (u (mirror e t z) - u z) / 8 := min_le_left _ _
  have hsmall : ε ≤ μ * t / 4 := min_le_right _ _
  obtain ⟨p, hp, hclose, hΔ⟩ := hu.approx ε hε
  let cap := closedUnitBall 1 ∩ {x | 0 ≤ height e t x}
  let q := fun x => height e t x ^ 2
  let w := (μ * t) • q - (p - p ∘ mirror e t)
  have hq : ContDiff ℝ ∞ q := (height_smooth e t).pow 2
  have hv := hp.comp (mirror_smooth e t)
  have hμq : ContDiff ℝ ∞ ((μ * t) • q) := hq.const_smul (μ * t)
  have hdiff : ContDiff ℝ ∞ (p - p ∘ mirror e t) := hp.sub hv
  have hw : ContDiff ℝ ∞ w := hμq.sub hdiff
  have heq (x : E 1) : w x =
      μ * t * (height e t x)^2 - (p x - p (mirror e t x)) := rfl
  have hc : IsCompact cap := (isCompact_closedBall (0 : E 1) 1).inter_right
    (isClosed_le continuous_const (height_smooth e t).continuous)
  have hpos : 2 * ε < w z := by
    rw [heq]
    have hs : 0 ≤ μ * t * height e t z ^ 2 := by positivity
    linarith [(abs_le.mp (hclose z hz)).2,
      (abs_le.mp (hclose _ (mirror_closed he ht.le hz hd))).1]
  obtain ⟨x, ⟨hx,h⟩, hm⟩ := hc.exists_isMaxOn ⟨z,hz,hd⟩ hw.continuous.continuousOn
  change 0 ≤ height e t x at h
  have hwx := hpos.trans_le (hm (show z ∈ cap from ⟨hz,hd⟩))
  rw [heq] at hwx
  have hgt : 0 < height e t x := by
    refine h.lt_of_ne ?_
    intro hh
    have hm' : mirror e t x = x := by simp [mirror, ← hh]
    rw [hm', ← hh] at hwx
    linarith
  have hxB : x ∈ unitBall 1 := by
    rw [unitBall, ← closedBall_sdiff_sphere]
    refine ⟨hx, ?_⟩
    intro hs
    have hn := mem_sphere_zero_iff_norm.mp hs
    have hR := mirror_norm he t x
    rw [hn] at hR
    have hy := mirror_closed he ht.le hx h
    have hU := hu.barrier _ hy
    rw [hR] at hU
    have hle : height e t x ≤ 1 := by
      have hi := real_inner_le_norm e x
      rw [he,hn] at hi
      unfold height
      linarith
    have hsq : (height e t x)^2 ≤ 4 * height e t x := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsq (mul_pos hμ ht).le
    linarith [hu.boundary _ hs, (abs_le.mp (hclose x hx)).1, (abs_le.mp (hclose _ hy)).2]
  have hloc : IsLocalMax w x := hm.localize.isLocalMax (by
    filter_upwards [isOpen_ball.mem_nhds hxB,
      (isOpen_lt continuous_const (height_smooth e t).continuous).mem_nhds hgt] with y hy hh
    exact ⟨ball_subset_closedBall hy, le_of_lt hh⟩)
  have hL := laplacian_le_at_max hw hloc
  have h2 := (hq.of_le two_le_inf).contDiffAt (x := x)
  have hv2 := (hv.of_le two_le_inf).contDiffAt (x := x)
  have hp2 := (hp.of_le two_le_inf).contDiffAt (x := x)
  unfold w at hL
  rw [(hμq.of_le two_le_inf).contDiffAt.laplacian_sub (hdiff.of_le two_le_inf).contDiffAt,
    laplacian_smul (μ * t) h2, smul_eq_mul,
    show Δ q x = 2 from height_square_laplacian he t x,
    hp2.laplacian_sub hv2, mirror_laplacian he] at hL
  have hh := hb x hx h
  unfold defect at hh
  linarith [(abs_le.mp (hΔ x hxB)).2, (abs_le.mp (hΔ _ (mirror_inside he ht.le hxB h))).1]

end PaperAudit.Disc.ApproxEquation
