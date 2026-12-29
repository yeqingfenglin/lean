import CheegerColding.LimitContraction

/-!
# Radial surjectivity on volume cones

When volumes at a pole scale exactly, the compact radial comparison
saturates for all concentric balls. Full support then gives a pointwise
extension to any prescribed distance from the pole.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [IsFiniteMeasureOnCompacts μ] {n : ℕ} {p : Y} {c : ℝ}

omit [BorelSpace Y] in
theorem closedBall_power_of_ball_power
    (hv : ∀ R : ℝ, 0 < R → μ.real (ball p R) = c * R^n) {R : ℝ} (hR : 0 < R) :
    μ.real (closedBall p R) = c * R^n := by
  refine le_antisymm ?_ ((hv R hR).symm.trans_le
    (measureReal_mono ball_subset_closedBall (isCompact_closedBall _ _).measure_lt_top.ne))
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] R) (𝓝 R) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto ((ht.pow n).const_mul c)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← hv t (hR.trans ht)]
  exact measureReal_mono (closedBall_subset_ball ht) measure_ball_lt_top.ne

variable [μ.IsOpenPosMeasure]

theorem CompactRadialComparison.radial_surjective (h : CompactRadialComparison n 0 μ)
    (hv : ∀ R : ℝ, 0 < R → μ.real (ball p R) = c * R^n)
    {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (ht₁ : t ≤ 1) :
    ball p (t*R) ⊆ radialImage p t (closedBall p R) := by
  let S := closedBall p R
  let T := radialImage p t S
  have hs : IsCompact S := isCompact_closedBall _ _
  have hT : IsCompact T := compact_radialImage p ht.le hs
  have hin : T ⊆ closedBall p (t*R) := radialImage_subset ht.le (Subset.refl _)
  have hl : μ.real (closedBall p (t*R)) ≤ μ.real T := by
    have hh := h p (show 0 < R+1 by positivity) ht ht₁ hs (closedBall_subset_ball (lt_add_one R))
    simp only [contractionFactor,zero_mul,Real.exp_zero,one_pow,one_mul,inv_mul_eq_div] at hh
    have hh' := (le_div_iff₀ (pow_pos ht n)).mp hh
    rw [closedBall_power_of_ball_power hv (mul_pos ht hR),mul_pow]
    unfold S at hh'
    rw [closedBall_power_of_ball_power hv hR] at hh'
    calc
      _ = c * R^n * t^n := by ring
      _ ≤ _ := hh'
  have hf : μ (closedBall p (t*R)) ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hnull : μ (closedBall p (t*R) \ T) = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top_of_subset sdiff_subset hf)).mp
    rw [measureReal_sdiff hin hT.measurableSet hf,sub_eq_zero]
    exact le_antisymm hl (measureReal_mono hin hf)
  intro x hx
  by_contra hn
  have hp := (isOpen_ball.sdiff hT.isClosed).measure_pos μ
    (show (ball p (t*R) \ T).Nonempty from ⟨x,hx,hn⟩)
  exact hp.ne' (measure_mono_null (sdiff_subset_sdiff_left ball_subset_closedBall) hnull)

theorem CompactRadialComparison.extend_to (h : CompactRadialComparison n 0 μ)
    (hv : ∀ R : ℝ, 0 < R → μ.real (ball p R) = c * R^n)
    {x : Y} (hx : x ≠ p) {D : ℝ} (hD : dist x p ≤ D) :
    ∃ b : Y, dist p b = D ∧ dist p x + dist x b = D := by
  have hd := dist_pos.mpr hx
  have hd' := hd.trans_le hD
  let t := dist x p / D
  have ht : 0 < t := div_pos hd hd'
  have hte : t * D = dist x p := div_mul_cancel₀ _ hd'.ne'
  have hin : x ∈ ball p (t*(D+1)) := mem_ball.mpr (hte.symm.trans_lt
    (mul_lt_mul_of_pos_left (lt_add_one D) ht))
  obtain ⟨b,_,hb,hb'⟩ := h.radial_surjective hv (by positivity) ht
    ((div_le_one hd').mpr hD) hin
  have he := mul_left_cancel₀ ht.ne' (hb'.symm.trans hte.symm)
  rw [he] at hb
  refine ⟨b,(dist_comm _ _).trans he,?_⟩
  rw [dist_comm p x,dist_comm x b,hb,← hte]
  ring

end CheegerColding
