import KahlerRigidity.ContactTrace

/-!
# A cutoff in logarithmic radius

For finite radius R the inverse cutoff diverges at both ends of the
punctured ball. Its differential inequality bounds the weighted maximum
by 12/R² independently of the curvature near either end.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Filter Set
open scoped Topology ContDiff Manifold

namespace KahlerRigidity.Liu.ParallelComplexStructure

def curvatureBarrier (R M t : ℝ) : ℝ :=
  M * (1 + (Real.log R - t)) / (1 - radialWeight t / R ^ 2) ^ 2

private def firstBarrier (R M t : ℝ) : ℝ :=
  let u := radialWeight t / R ^ 2
  M * (-(1 - u) + 4 * (1 + (Real.log R - t)) * u) / (1 - u) ^ 3

private def secondBarrier (R M t : ℝ) : ℝ :=
  let u := radialWeight t / R ^ 2
  M * (-8 * u * (1 - u) + (1 + (Real.log R - t)) * (8 * u + 16 * u ^ 2)) / (1 - u) ^ 4

theorem weight_log {r : ℝ} (hr : 0 < r) :
    radialWeight (Real.log r) = r ^ 2 := by
  rw [radialWeight, two_mul, Real.exp_add, Real.exp_log hr, pow_two]

private theorem scaled_radius_lt {R t : ℝ} (hR : 0 < R) (ht : t < Real.log R) :
    radialWeight t / R ^ 2 < 1 := by
  rw [div_lt_one (by positivity), ← weight_log hR]
  exact Real.exp_lt_exp.mpr (by linarith)

private theorem radius_deriv (R t : ℝ) :
    HasDerivAt (fun s => radialWeight s / R ^ 2) (2 * (radialWeight t / R ^ 2)) t := by
  have h := ((weight_smooth.differentiable (by simp) t).hasDerivAt.div_const (R ^ 2))
  rwa [weight_first, mul_div_assoc] at h

private theorem barrier_deriv {R t : ℝ} (hR : 0 < R) (ht : t < Real.log R) (M : ℝ) :
    HasDerivAt (curvatureBarrier R M) (firstBarrier R M t) t := by
  have hu := radius_deriv R t
  have hn := (sub_pos.mpr (scaled_radius_lt hR ht)).ne'
  have h := ((hasDerivAt_const t (1:ℝ)).add
    ((hasDerivAt_const t (Real.log R)).sub (hasDerivAt_id' t))).const_mul M
  refine (h.div (((hasDerivAt_const t (1:ℝ)).sub hu).pow 2) (pow_ne_zero _ hn)).congr_deriv ?_
  unfold firstBarrier
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply]
  generalize radialWeight t / R ^ 2 = z at *
  field_simp
  ring

private theorem barrier_deriv₂ {R t : ℝ} (hR : 0 < R) (ht : t < Real.log R) (M : ℝ) :
    HasDerivAt (firstBarrier R M) (secondBarrier R M t) t := by
  have hu := radius_deriv R t
  have hn := (sub_pos.mpr (scaled_radius_lt hR ht)).ne'
  have hL := (hasDerivAt_const t (1:ℝ)).add
    ((hasDerivAt_const t (Real.log R)).sub (hasDerivAt_id' t))
  have hd := (hasDerivAt_const t (1:ℝ)).sub hu
  have h := (hd.neg.add ((hL.const_mul 4).mul hu)).const_mul M
  refine (h.div (hd.pow 3) (pow_ne_zero _ hn)).congr_deriv ?_
  unfold secondBarrier
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.mul_apply]
  generalize radialWeight t / R ^ 2 = z at *
  field_simp
  ring

private theorem barrier_second_lt {R M t : ℝ} (hR : 0 < R)
    (ht : t < Real.log R) (hM : 12 / R ^ 2 < M) :
    secondBarrier R M t < 2 * radialWeight t * curvatureBarrier R M t ^ 2 := by
  let u := radialWeight t / R ^ 2
  let L := 1 + (Real.log R - t)
  have hu : 0 < u := div_pos (weight_pos _) (by positivity)
  have hu' : u < 1 := scaled_radius_lt hR ht
  have hL : 1 < L := by unfold L; linarith
  have hL₀ := zero_lt_one.trans hL
  have hM₀ : 0 < M := lt_trans (by positivity) hM
  have h₁ : -8 * u * (1-u) + L * (8*u + 16*u^2) < 24 * L * u := by
    nlinarith only [mul_pos hu (sub_pos.mpr hu'),
      mul_pos hL₀ (mul_pos hu (sub_pos.mpr hu'))]
  have h₂ : 12 * u < radialWeight t * M * L := by
    have hlt : 12 * u < radialWeight t * M := by
      unfold u
      rw [show 12 * (radialWeight t / R^2) = radialWeight t * (12/R^2) by ring]
      exact mul_lt_mul_of_pos_left hM (weight_pos t)
    exact hlt.trans (lt_mul_of_one_lt_right (mul_pos (weight_pos t) hM₀) hL)
  change M * (-8 * u * (1-u) + L * (8*u + 16*u^2)) / (1-u)^4 <
    2 * radialWeight t * (M * L / (1-u)^2)^2
  have hn := sub_pos.mpr hu'
  rw [show 2 * radialWeight t * (M * L / (1-u)^2)^2 =
    (2 * radialWeight t * (M * L)^2) / (1-u)^4 by rw [div_pow (M*L), ← pow_mul (1-u),
      show 2 * 2 = (4 : ℕ) from rfl, mul_div_assoc]]
  apply (div_lt_div_iff_of_pos_right (by positivity : 0 < (1-u)^4)).mpr
  linarith only [mul_lt_mul_of_pos_left h₁ hM₀, mul_lt_mul_of_pos_left h₂ (mul_pos hM₀ hL₀)]

/-- A global smooth representative of the comparison test is needed only
in a neighborhood of the maximizing logarithmic radius. -/
theorem barrier_test {R M t : ℝ} (hR : 0 < R) (ht : t < Real.log R)
    (hM : 12 / R ^ 2 < M) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ b =ᶠ[𝓝 t] curvatureBarrier R M ∧
      deriv (deriv b) t < 2 * radialWeight t * b t ^ 2 := by
  obtain ⟨χ, _, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℝ)) t).mem_iff.mp
    (gt_mem_nhds ht)
  let b (s : ℝ) := χ s * curvatureBarrier R M s
  have he : b =ᶠ[𝓝 t] curvatureBarrier R M := by
    filter_upwards [χ.eventuallyEq_one] with s hs
    simp [b,hs]
  refine ⟨b, ?_, he, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro s
    by_cases hs : s < Real.log R
    · have hc : ContDiffAt ℝ ∞ χ s := contMDiffAt_iff_contDiffAt.mp χ.contMDiffAt
      have hn := (sub_pos.mpr (scaled_radius_lt hR hs)).ne'
      have hw := weight_smooth
      apply hc.mul
      unfold curvatureBarrier
      exact (contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_const.sub contDiffAt_id))).div
        ((contDiffAt_const.sub (hw.contDiffAt.div_const _)).pow 2) (pow_ne_zero _ hn)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hz := notMem_tsupport_iff_eventuallyEq.mp (fun h => hs (hχ h))
      filter_upwards [hz] with z hz
      simp [b,hz]
  · have hd : deriv b =ᶠ[𝓝 t] firstBarrier R M := by
      filter_upwards [he.deriv, gt_mem_nhds ht] with s hs hlt
      exact hs.trans (barrier_deriv hR hlt M).deriv
    rw [hd.deriv_eq, (barrier_deriv₂ hR ht M).deriv, he.self_of_nhds]
    exact barrier_second_lt hR ht hM

/-- The value at the pole is assigned by continuity. -/
def curvatureCutoff (R r : ℝ) : ℝ :=
  if r = 0 then 0 else (1 - r ^ 2 / R ^ 2) ^ 2 / (1 + (Real.log R - Real.log r))

theorem cutoff_pos {R r : ℝ} (hr : 0 < r) (hlt : r < R) : 0 < curvatureCutoff R r := by
  rw [curvatureCutoff, if_neg hr.ne']
  have h₁ := sub_pos.mpr (Real.log_lt_log hr hlt)
  have h₂ : 0 < 1 - r ^ 2 / R ^ 2 := sub_pos.mpr ((div_lt_one (by nlinarith)).mpr
    (by nlinarith))
  positivity

theorem cutoff_outer {R : ℝ} (hR : 0 < R) : curvatureCutoff R R = 0 := by
  simp [curvatureCutoff,hR.ne']

theorem cutoff_cont_at {R r : ℝ} (hr : 0 < r) (hle : r ≤ R) :
    ContinuousAt (curvatureCutoff R) r := by
  have h₁ : 0 < 1 + (Real.log R - Real.log r) := by
    linarith only [Real.log_le_log hr hle]
  apply ContinuousAt.congr (f := fun s => (1 - s ^ 2 / R ^ 2) ^ 2 /
    (1 + (Real.log R - Real.log s)))
  · have := hr.ne'
    have : R ≠ 0 := (hr.trans_le hle).ne'
    fun_prop (disch := positivity)
  · filter_upwards [lt_mem_nhds hr] with s hs
    simp only [curvatureCutoff, if_neg (show 0 < s from hs).ne']

theorem cutoff_zero (R : ℝ) : Tendsto (curvatureCutoff R) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun s => 1 + (Real.log R - Real.log s)) (𝓝[>] 0) atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_const_nhds.add_atTop (tendsto_const_nhds.add_atTop
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero))
  have hn : ContinuousAt (fun s : ℝ => (1 - s ^ 2 / R ^ 2) ^ 2) 0 := by
    exact (continuousAt_const.sub ((continuousAt_id.pow 2).div_const _)).pow _
  apply (hn.continuousWithinAt.div_atTop ht).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [curvatureCutoff, if_neg (show 0 < s from hs).ne']

theorem cutoff_mul_barrier {R r : ℝ} (hr : 0 < r) (hlt : r < R) (M : ℝ) :
    curvatureCutoff R r * curvatureBarrier R M (Real.log r) = M := by
  rw [curvatureCutoff, if_neg hr.ne', curvatureBarrier, weight_log hr]
  have h₁ : 0 < 1 + (Real.log R - Real.log r) := by
    linarith only [Real.log_lt_log hr hlt]
  have h₂ : 0 < 1 - r ^ 2 / R ^ 2 := sub_pos.mpr ((div_lt_one (by nlinarith)).mpr
    (by nlinarith))
  field_simp

/-- On a fixed interior sphere the inverse cutoff grows at most
logarithmically in R. Hence an O(R⁻²) estimate forces vanishing. -/
theorem cutoff_vanish {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (h : ∀ R > r, curvatureCutoff R r * c ≤ 12 / R ^ 2) : c = 0 := by
  by_contra hne
  have hc' := hc.lt_of_ne (Ne.symm hne)
  obtain ⟨R,hR⟩ := exists_gt (max (2 * r) (max 1 (48 * (2 + |Real.log r|) / c)))
  obtain ⟨h₂,h₁,h₃⟩ := (show 2 * r < R ∧ 1 < R ∧ 48 * (2 + |Real.log r|) / c < R by
    simpa only [max_lt_iff] using hR)
  have hrR : r < R := by linarith
  have hR₀ := hr.trans hrR
  have hL : 0 < 1 + (Real.log R - Real.log r) := by linarith only [Real.log_lt_log hr hrR]
  have hL' : 1 + (Real.log R - Real.log r) ≤ R * (2 + |Real.log r|) := by
    linarith only [Real.log_le_sub_one_of_pos hR₀, neg_le_abs (Real.log r), hR₀,
      mul_le_mul_of_nonneg_right h₁.le (abs_nonneg (Real.log r))]
  have hsq : (1:ℝ) / 4 ≤ (1 - r ^ 2 / R ^ 2) ^ 2 := by
    have hlt : r ^ 2 / R ^ 2 < 1 / 2 := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    nlinarith only [hlt]
  have ht := h R hrR
  rw [curvatureCutoff, if_neg hr.ne', div_mul_eq_mul_div,
    div_le_div_iff₀ hL (by positivity)] at ht
  have h₄ := mul_lt_mul_of_pos_left ((div_lt_iff₀ hc').mp h₃) hR₀
  linarith only [ht, h₄, hL', mul_le_mul_of_nonneg_right hsq
    (show 0 ≤ c * R ^ 2 by positivity)]

theorem cutoff_tendsto_zero {α : Type*} {l : Filter α} {r : α → ℝ}
    (R : ℝ) (hr : Tendsto r l (𝓝 0)) (hn : ∀ i, 0 ≤ r i) :
    Tendsto (fun i => curvatureCutoff R (r i)) l (𝓝 0) := by
  have h : ContinuousWithinAt (curvatureCutoff R) (Ioi 0) 0 := by
    rw [ContinuousWithinAt, show curvatureCutoff R 0 = 0 by simp [curvatureCutoff]]
    exact cutoff_zero R
  rw [continuousWithinAt_Ioi_iff_Ici] at h
  have he := h.tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hr,show ∀ᶠ i in l, r i ∈ Ici 0 from Eventually.of_forall hn⟩)
  rw [show curvatureCutoff R 0 = 0 by simp [curvatureCutoff]] at he
  exact he

end KahlerRigidity.Liu.ParallelComplexStructure
