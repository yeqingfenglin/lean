import CheegerColding.BishopGromov

/-!
# Asymptotic volume ratios under nonnegative Ricci curvature

The unnormalized asymptotic volume ratio is independent of the center.
It gives the sharp uniform lower coefficient for balls at every scale.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding.BlowDown

universe u
variable {m : ℕ} {X : Type u} [MetricSpace X] {p : X}
    {Z : Type*} [MetricSpace Z] {o : Z}
variable [MeasurableSpace X] [BorelSpace X]
open PoincareMT RiemannianMetric

/-- Unnormalized volume ratio in real dimension `m+1`. -/
def ratio (M : RicciModel m 0 X) (x : X) (s : ℝ) : ℝ :=
  M.volume.real (ball x s) / s^(m+1)

/-- The limit at infinity of the unnormalized volume ratios. -/
def asymptoticRatio (M : RicciModel m 0 X) (x : X) : ℝ :=
  ⨅ s : Ioi (0 : ℝ), ratio M x s.val

variable (M : RicciModel m 0 X) (x : X) {s t : ℝ}

theorem ratio_nonneg (hs : 0 < s) : 0 ≤ ratio M x s :=
  div_nonneg measureReal_nonneg (pow_nonneg hs.le _)

theorem ratio_le_euclidean (hs : 0 < s) : ratio M x s ≤ euclideanUnitBallVolume (m+1) := by
  apply (div_le_iff₀ (pow_pos hs _)).mpr
  have h := M.volume_le_model le_rfl x hs
  rwa [zero_pow (by decide : 2 ≠ 0),modelVolume_zero_curvature (by omega : 1 ≤ m+1)] at h

theorem ratio_antitone : AntitoneOn (ratio M x) (Ioi 0) := by
  intro s hs t ht hst
  have h := M.bishop_gromov le_rfl x hs hst
  rw [zero_pow (by decide : 2 ≠ 0),modelVolume_zero_curvature (by omega : 1 ≤ m+1),
    modelVolume_zero_curvature (by omega : 1 ≤ m+1),← mul_assoc,← mul_assoc,mul_right_comm,
    mul_right_comm (M.volume.real (ball x s))] at h
  exact (div_le_div_iff₀ (pow_pos ht _) (pow_pos hs _)).mpr
    (le_of_mul_le_mul_right h (euclideanUnitBallVolume_pos _))

theorem asymptoticRatio_nonneg : 0 ≤ asymptoticRatio M x :=
  le_ciInf fun s => ratio_nonneg M x s.property

theorem asymptoticRatio_le (hs : 0 < s) : asymptoticRatio M x ≤ ratio M x s := by
  refine ciInf_le (f := fun t : Ioi (0 : ℝ) => ratio M x t.val) ?_ ⟨s,hs⟩
  exact ⟨0,by rintro _ ⟨r,rfl⟩; exact ratio_nonneg M x r.property⟩

theorem ratio_tendsto : Tendsto (ratio M x) atTop (𝓝 (asymptoticRatio M x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨s,hs⟩ := exists_lt_of_ciInf_lt (show asymptoticRatio M x < asymptoticRatio M x + ε
    from lt_add_of_pos_right _ hε)
  filter_upwards [eventually_ge_atTop s.val] with t ht
  have ht' := s.property.trans_le ht
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (asymptoticRatio_le M x ht'))]
  exact sub_lt_iff_lt_add'.mpr ((ratio_antitone M x s.property ht' ht).trans_lt hs)

theorem ratio_shift_bound (y : X) (hs : 0 < s) (ht : 0 < t) (h : s + dist x y ≤ t) :
    ratio M x s ≤ (t/s)^(m+1) * ratio M y t := by
  let _ : ProperSpace X := M.proper
  unfold ratio
  refine (div_le_div_of_nonneg_right
    (measureReal_mono (μ := M.volume) (ball_subset_ball' h) measure_ball_lt_top.ne)
    (pow_nonneg hs.le _)).trans_eq ?_
  rw [div_pow]
  field_simp

theorem asymptoticRatio_le_of_shift (y : X) : asymptoticRatio M x ≤ asymptoticRatio M y := by
  have ht : Tendsto (fun r : ℝ => r + dist x y) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right dist_nonneg) tendsto_id
  have h₁ : Tendsto (fun r : ℝ => 1 + dist x y / r) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun r : ℝ => dist x y / r) atTop (𝓝 0))
  have h₂ := (h₁.pow (m+1)).mul ((ratio_tendsto M y).comp ht)
  rw [one_pow,one_mul] at h₂
  apply le_of_tendsto_of_tendsto (ratio_tendsto M x) h₂
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have ht' := add_pos_of_pos_of_nonneg hs (dist_nonneg (x := x) (y := y))
  simpa only [Function.comp_apply,add_div,div_self hs.ne'] using
    ratio_shift_bound M x y hs ht' le_rfl

theorem asymptoticRatio_eq (y : X) : asymptoticRatio M x = asymptoticRatio M y :=
  le_antisymm (asymptoticRatio_le_of_shift M x y) (asymptoticRatio_le_of_shift M y x)

/-- The same lower coefficient at every center and radius. -/
theorem volume_lower (y : X) (hs : 0 < s) :
    asymptoticRatio M x * s^(m+1) ≤ M.volume.real (ball y s) := by
  rw [asymptoticRatio_eq M x y]
  exact (le_div_iff₀ (pow_pos hs _)).mp (asymptoticRatio_le M y hs)

/-- The growth condition in the Kähler argument. -/
def MaximalVolumeGrowth (μ : Measure X) (n : ℕ) : Prop :=
  ∃ x : X, ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r →
    c * r^(2*n) ≤ (μ (ball x r)).toReal

theorem maximalVolumeGrowth_iff {n : ℕ} (hdim : m+1 = 2*n) :
    MaximalVolumeGrowth M.volume n ↔ 0 < asymptoticRatio M x := by
  constructor
  · rintro ⟨y,c,hc,h⟩
    rw [asymptoticRatio_eq M x y]
    apply hc.trans_le
    refine le_ciInf fun s => (le_div_iff₀ (pow_pos s.property _)).mpr ?_
    rw [hdim]
    exact h _ s.property
  · intro h
    refine ⟨x,_,h,fun r hr => ?_⟩
    rw [← hdim]
    exact volume_lower M x x hr

end CheegerColding.BlowDown
