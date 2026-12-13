import DiscPlane

/-! Sliding a plane across the disc via an explicit quadratic comparison.

At any positive plane position where comparison holds, the Laplacian of the
difference of the original and reflected solutions is nonpositive. Compactness
keeps it smaller than the Laplacian of a small quadratic on nearby caps.
The boundary values of that quadratic are controlled by a radial barrier.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open KEBall Filter InnerProductSpace Metric Set
open scoped ContDiff Laplacian Topology RealInnerProductSpace

noncomputable section
namespace PaperAudit.Disc

variable {e : E 1} {t μ : ℝ} {u : E 1 → ℝ}

structure Equation (μ : ℝ) (u : E 1 → ℝ) : Prop where
  positive : 0 < μ
  smooth : ContDiff ℝ ∞ u
  boundary : ∀ x ∈ unitSphere 1, u x = 0
  pde : ∀ x ∈ unitBall 1, Δ u x = 4 * μ * Real.exp (-u x)

private theorem two_le_inf : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) :=
  ENat.natCast_le_of_coe_top_le_withTop le_rfl 2

theorem Equation.barrier (hu : Equation μ u) :
    ∀ x ∈ closedUnitBall 1, u x ≤ μ * (‖x‖ ^ 2 - 1) := by
  have hμ := hu.positive
  have hneg := DiscPolynomial.disc_nonpositive_of_laplacian_nonneg hu.smooth
    (fun x hx => by rw [hu.pde x hx]; positivity) (fun x hx => (hu.boundary x hx).le)
  let q := fun x : E 1 => ‖x‖ ^ 2 - 1
  have hq : ContDiff ℝ ∞ q := (contDiff_norm_sq ℝ).sub contDiff_const
  have hμq : ContDiff ℝ ∞ (μ • q) := hq.const_smul μ
  have hΔ (x : E 1) (hx : x ∈ unitBall 1) : 0 ≤ Δ (u - μ • q) x := by
    rw [(hu.smooth.of_le two_le_inf).contDiffAt.laplacian_sub
        (hμq.of_le two_le_inf).contDiffAt,
      laplacian_smul μ (hq.of_le two_le_inf).contDiffAt, smul_eq_mul, hu.pde x hx,
      show Δ q x = 4 from BrezisMerle.laplacian_disc_quadratic x]
    have h := Real.one_le_exp_iff.mpr (neg_nonneg.mpr (hneg x (ball_subset_closedBall hx)))
    nlinarith
  intro x hx
  apply sub_nonpos.mp
  exact DiscPolynomial.disc_nonpositive_of_laplacian_nonneg (u := u - μ • q)
    (hu.smooth.sub hμq) hΔ
    (fun z hz => by simp [q, hu.boundary z hz, mem_sphere_zero_iff_norm.mp hz]) x hx

def Good (u : E 1 → ℝ) (e : E 1) (t : ℝ) : Prop :=
  ∀ x ∈ closedUnitBall 1, 0 ≤ height e t x → u (mirror e t x) ≤ u x

def defect (μ : ℝ) (u : E 1 → ℝ) (e : E 1) (t : ℝ) (x : E 1) :=
  4 * μ * Real.exp (-u x) - 4 * μ * Real.exp (-u (mirror e t x))

theorem Equation.compare (hu : Equation μ u) (he : ‖e‖ = 1) (ht : 0 < t)
    (hb : ∀ x ∈ closedUnitBall 1, 0 ≤ height e t x → defect μ u e t x < 2 * μ * t) :
    Good u e t := by
  let cap := closedUnitBall 1 ∩ {x | 0 ≤ height e t x}
  let q := fun x => height e t x ^ 2
  let w := (μ * t) • q - (u - u ∘ mirror e t)
  have hμ := hu.positive
  have hq : ContDiff ℝ ∞ q := (height_smooth e t).pow 2
  have hv := hu.smooth.comp (mirror_smooth e t)
  have hμq : ContDiff ℝ ∞ ((μ * t) • q) := hq.const_smul (μ * t)
  have hdiff : ContDiff ℝ ∞ (u - u ∘ mirror e t) := hu.smooth.sub hv
  have hw : ContDiff ℝ ∞ w := hμq.sub hdiff
  have heq (x : E 1) : w x =
      μ * t * (height e t x)^2 - (u x - u (mirror e t x)) := rfl
  have hc : IsCompact cap := (isCompact_closedBall (0 : E 1) 1).inter_right
    (isClosed_le continuous_const (height_smooth e t).continuous)
  intro z hz hd
  by_contra! hbad
  have hpos : 0 < w z := by
    rw [heq]
    exact sub_pos.mpr ((sub_neg.mpr hbad).trans_le (by positivity))
  obtain ⟨x, ⟨hx,h⟩, hm⟩ := hc.exists_isMaxOn ⟨z,hz,hd⟩ hw.continuous.continuousOn
  change 0 ≤ height e t x at h
  have hwx := hpos.trans_le (hm (show z ∈ cap from ⟨hz,hd⟩))
  rw [heq] at hwx
  have hgt : 0 < height e t x := by
    refine h.lt_of_ne ?_
    intro hh
    have hm' : mirror e t x = x := by simp [mirror, ← hh]
    simp [hm', ← hh] at hwx
  have hxB : x ∈ unitBall 1 := by
    rw [unitBall, ← closedBall_sdiff_sphere]
    refine ⟨hx, ?_⟩
    intro hs
    have hn := mem_sphere_zero_iff_norm.mp hs
    have hR := mirror_norm he t x
    rw [hn] at hR
    have hy : mirror e t x ∈ closedUnitBall 1 := by
      rw [closedUnitBall, mem_closedBall_zero_iff]
      nlinarith [mul_nonneg ht.le h]
    have hU := hu.barrier _ hy
    rw [hR] at hU
    have hle : height e t x ≤ 1 := by
      have hi := real_inner_le_norm e x
      rw [he,hn] at hi
      unfold height
      linarith
    have hsq : (height e t x)^2 ≤ 4 * height e t x := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsq (mul_pos hμ ht).le
    rw [hu.boundary _ hs] at hwx
    linarith
  have hloc : IsLocalMax w x := hm.localize.isLocalMax (by
    filter_upwards [isOpen_ball.mem_nhds hxB,
      (isOpen_lt continuous_const (height_smooth e t).continuous).mem_nhds hgt] with y hy hh
    exact ⟨ball_subset_closedBall hy, le_of_lt hh⟩)
  have hL := laplacian_le_at_max hw hloc
  have h2 := (hq.of_le two_le_inf).contDiffAt (x := x)
  have hv2 := (hv.of_le two_le_inf).contDiffAt (x := x)
  have hu2 := (hu.smooth.of_le two_le_inf).contDiffAt (x := x)
  unfold w at hL
  rw [(hμq.of_le two_le_inf).contDiffAt.laplacian_sub (hdiff.of_le two_le_inf).contDiffAt,
    laplacian_smul (μ * t) h2, smul_eq_mul,
    show Δ q x = 2 from height_square_laplacian he t x,
    hu2.laplacian_sub hv2, mirror_laplacian he,
    hu.pde x hxB, hu.pde _ (mirror_inside he ht.le hxB h)] at hL
  have hh := hb x hx h
  unfold defect at hh
  linarith

end PaperAudit.Disc
