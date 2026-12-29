import CheegerColding.BlowDownPointed

/-!
# Radial control of preimages and the converse approximation criterion
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding.BlowDown

variable {X Z Y : Type*} [MetricSpace X] [MetricSpace Z] [MetricSpace Y]
    {p : X} {o q : Z} {y : Y}
    {W : ℕ → Type*} [∀ i, MetricSpace (W i)] {r : ℕ → Ioi (0 : ℝ)}

/-- The radial control in `BallApprox.dense` follows by estimating
distortion on a slightly larger ball. -/
theorem approximates_of_pointed (e : ∀ i, X ≃ W i)
    (he : ∀ i a b, dist (e i a) (e i b) = dist a b / (r i).val)
    (c : ℕ → X) (L : PointedLimit y W (fun i => e i (c i))) :
    Approximates y r (fun i z => (e i).symm (L.sample i z)) := by
  intro R hR ε hε
  let δ := ε/2
  have hd : 0 < δ := half_pos hε
  filter_upwards [L.dense R hR δ hd,L.distortion (R+δ) (by positivity) δ hd]
    with i hden hdis
  constructor
  · intro a b ha hb
    rw [← he,(e i).apply_symm_apply,(e i).apply_symm_apply]
    exact (hdis a (mem_closedBall.mpr (ha.trans (le_add_of_nonneg_right hd.le)))
      b (mem_closedBall.mpr (hb.trans (le_add_of_nonneg_right hd.le)))).trans
      (half_le_self hε.le)
  · intro x hx
    rw [L.base,(e i).symm_apply_apply,← he] at hx
    obtain ⟨z,hz,hz'⟩ := hden (e i x) (mem_closedBall.mpr hx)
    have ht := (abs_le.mp (hdis z hz y (mem_closedBall_self (by positivity)))).1
    rw [L.base] at ht
    refine ⟨z,?_,?_⟩
    · rw [L.base,(e i).symm_apply_apply,← he]
      linarith only [ht,hz',dist_triangle (L.sample i z) (e i x) (e i (c i)),
        show δ = ε/2 from rfl]
    · rw [← he,(e i).apply_symm_apply,dist_comm]
      exact hz'.trans (half_le_self hε.le)

theorem tangentAt_iff : TangentAt q y ↔ Nonempty (CheegerColding.TangentAt q y) := by
  refine ⟨TangentAt.pointed,?_⟩
  rintro ⟨A⟩ R hR ε hε l hl
  let e : ∀ i, Z ≃ Rescaling Z (A.scale i) :=
    fun _ => ⟨Rescaling.mk,Rescaling.val,fun _ => rfl,fun _ => rfl⟩
  have h := approximates_of_pointed (r := A.scale) e (fun _ _ _ => rfl)
    (fun _ => q) A.limit
  obtain ⟨i,hi,hi'⟩ := ((h R hR ε hε).and (A.vanishes.eventually (gt_mem_nhds hl))).exists
  exact ⟨(A.scale i).val,(fun z => (e i).symm (A.limit.sample i z)),(A.scale i).property,hi',congrArg (e i).symm (A.limit.base i),hi⟩

theorem AtInfinity.of_pointed (e : ∀ i, X ≃ W i)
    (he : ∀ i a b, dist (e i a) (e i b) = dist a b / (r i).val)
    (hr : Tendsto (fun i => (r i).val) atTop atTop)
    (L : PointedLimit o W (fun i => e i p)) : AtInfinity p o := by
  have h := approximates_of_pointed e he (fun _ => p) L
  intro R hR ε hε t
  obtain ⟨i,hi,hi'⟩ := ((h R hR ε hε).and (hr.eventually (eventually_gt_atTop t))).exists
  exact ⟨(r i).val,(fun z => (e i).symm (L.sample i z)),(r i).property,hi',(congrArg (e i).symm (L.base i)).trans ((e i).symm_apply_apply _),hi⟩

theorem MovingLimit.of_bounded_drift (e : ∀ i, X ≃ W i)
    (he : ∀ i a b, dist (e i a) (e i b) = dist a b / (r i).val)
    (hr : Tendsto (fun i => (r i).val) atTop atTop)
    (c : ℕ → X) {C : ℝ} (hC : 0 < C) (hc : ∀ᶠ i in atTop, dist p (c i) ≤ C * (r i).val)
    (L : PointedLimit o W (fun i => e i (c i))) : MovingLimit p o := by
  have h := approximates_of_pointed e he c L
  intro R hR ε hε
  refine ⟨C,hC,fun t => ?_⟩
  obtain ⟨i,hi,hi',hd⟩ := ((h R hR ε hε).and
    ((hr.eventually (eventually_gt_atTop t)).and hc)).exists
  exact ⟨(r i).val,(fun z => (e i).symm (L.sample i z)),(r i).property,hi',by simpa only [L.base,(e i).symm_apply_apply] using hd,hi⟩

end CheegerColding.BlowDown
