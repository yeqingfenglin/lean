import PDEWeak.LLZPrepareGreen

/-!
# Convergence for the Green mean

First pass to the limit on physical balls. For nonnegative roots,
a uniform bound on the Green means of bounded approximations gives
radial integrability by Fatou's lemma. Dominated convergence then
applies to the outer integral as well.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
open Metric MeasureTheory Set Filter InteriorCMA InteriorCMA.Regularity
open scoped Topology ENNReal
open PshLines.FirstPass (ComplexModel)

namespace PDEWeak.RoughMixed
variable {n : ℕ} {o z : ComplexModel n} {t : ℝ}
local notation "X" => ComplexModel n

theorem radial_tendsto {h : ℕ → X → ℝ} {g d : X → ℝ}
    (hm : ∀ j, Measurable (h j)) (hb : ∀ j x, h j x ∈ Icc 0 (d x))
    (hl : ∀ᵐ x ∂volume, Tendsto (fun j => h j x) atTop (𝓝 (g x)))
    (hz : closedBall z t ⊆ ball o 2)
    (hi : IntegrableOn d (ball o 2) volume) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 t),
      Tendsto (fun j => s * ballMean (h j) s z) atTop (𝓝 (s * ballMean g s z)) := by
  have hs {s : ℝ} (hst : s ∈ Ioo 0 t) : closedBall z s ⊆ ball o 2 :=
    (closedBall_subset_closedBall hst.2.le).trans hz
  have hle (j : ℕ) (x : X) : ‖h j x‖ ≤ d x := by
    rw [Real.norm_of_nonneg (hb j x).1]
    exact (hb j x).2
  apply ae_restrict_of_forall_mem measurableSet_Ioo
  intro s hst
  apply Tendsto.const_mul
  simp only [ballMean_eq_setAverage _ _ hst.1,setAverage_eq,smul_eq_mul]
  apply Tendsto.const_mul
  exact tendsto_integral_of_dominated_convergence d
    (fun j => (hm j).aestronglyMeasurable) (hi.mono_set (hs hst))
    (fun j => Eventually.of_forall (hle j)) (ae_restrict_of_ae hl)

theorem radial_integrable_of_green_le {h : ℕ → X → ℝ} {g : X → ℝ} {C : ℕ → ℝ} {M : ℝ}
    (hm : ∀ j, Measurable (h j)) (hb : ∀ j x, h j x ∈ Icc 0 (g x))
    (hl : ∀ᵐ x ∂volume, Tendsto (fun j => h j x) atTop (𝓝 (g x)))
    (ht : 0 < t) (hz : closedBall z t ⊆ ball o 2)
    (hi : IntegrableOn g (ball o 2) volume)
    (hc : ∀ j x, h j x ≤ C j) (hM : ∀ j, green (h j) t z ≤ M) :
    IntegrableOn (fun s => s * ballMean g s z) (Ioo 0 t) volume := by
  have hs {s : ℝ} (hst : s ∈ Ioo 0 t) : closedBall z s ⊆ ball o 2 :=
    (closedBall_subset_closedBall hst.2.le).trans hz
  let F (j : ℕ) (s : ℝ) := s * ballMean (h j) s z
  have hm' (j : ℕ) : AEStronglyMeasurable (F j) (volume.restrict (Ioo 0 t)) :=
    (measurable_id.mul (measurable_ballMean (hm j) z)).aestronglyMeasurable
  apply integrable_of_tendsto (radial_tendsto hm hb hl hz hi) hm'
  apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M / (2 / t^2)))
  refine liminf_le_of_frequently_le ?_
  apply Eventually.frequently
  filter_upwards with j
  have ih : IntegrableOn (h j) (ball o 2) volume := by
    apply hi.mono' (hm j).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (hb j x).1]
    exact (hb j x).2
  have hp (s : ℝ) (hst : s ∈ Ioo 0 t) : 0 ≤ F j s :=
    mul_nonneg hst.1.le <| le_ballMean_of_ae hst.1 (hs hst) ih
      (Eventually.of_forall fun x => (hb j x).1)
  have hF : IntegrableOn (F j) (Ioo 0 t) volume := by
    refine (integrableOn_const (C := t * C j) measure_Ioo_lt_top.ne).mono' (hm' j) ?_
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro s hst
    rw [Real.norm_of_nonneg (hp s hst)]
    exact (mul_le_mul_of_nonneg_left
      (ballMean_le_on_ball hst.1 (hs hst) ih (C j) (fun x _ => hc j x)) hst.1.le).trans
        (mul_le_mul_of_nonneg_right hst.2.le ((hb j z).1.trans (hc j z)))
  rw [← ofReal_integral_norm_eq_lintegral_enorm hF]
  apply ENNReal.ofReal_le_ofReal
  have he : (∫ s in Ioo 0 t, ‖F j s‖) = ∫ s in Ioo 0 t, F j s :=
    setIntegral_congr_fun measurableSet_Ioo (fun s hs' => Real.norm_of_nonneg (hp s hs'))
  rw [he, le_div_iff₀' (by positivity : 0 < 2 / t^2)]
  simpa only [green, intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo, F] using hM j

theorem green_limit {h : ℕ → X → ℝ} {g d : X → ℝ}
    (hm : ∀ j, Measurable (h j)) (hb : ∀ j x, h j x ∈ Icc 0 (d x))
    (hl : ∀ᵐ x ∂volume, Tendsto (fun j => h j x) atTop (𝓝 (g x)))
    (ht : 0 < t) (hz : closedBall z t ⊆ ball o 2)
    (hi : IntegrableOn d (ball o 2) volume)
    (hr : IntegrableOn (fun s => s * ballMean d s z) (Ioo 0 t) volume) :
    Tendsto (fun j => green (h j) t z) atTop (𝓝 (green g t z)) := by
  have hs {s : ℝ} (hst : s ∈ Ioo 0 t) : closedBall z s ⊆ ball o 2 :=
    (closedBall_subset_closedBall hst.2.le).trans hz
  have hle (j : ℕ) (x : X) : ‖h j x‖ ≤ d x := by
    rw [Real.norm_of_nonneg (hb j x).1]
    exact (hb j x).2
  simp only [green,intervalIntegral.integral_of_le ht.le,integral_Ioc_eq_integral_Ioo]
  apply Tendsto.const_mul
  apply tendsto_integral_of_dominated_convergence _ _ hr
  · intro j
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro s hst
    have ih : IntegrableOn (h j) (ball o 2) volume :=
      hi.mono' (hm j).aestronglyMeasurable (Eventually.of_forall (hle j))
    have hp := le_ballMean_of_ae hst.1 (hs hst) ih
      (Eventually.of_forall (fun x => (hb j x).1))
    rw [Real.norm_of_nonneg (mul_nonneg hst.1.le hp)]
    apply mul_le_mul_of_nonneg_left _ hst.1.le
    rw [ballMean_eq_setAverage _ _ hst.1,ballMean_eq_setAverage _ _ hst.1,
      setAverage_eq,setAverage_eq,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono (ih.mono_set (hs hst))
      (hi.mono_set (hs hst)) (fun x => (hb j x).2)) (inv_nonneg.mpr measureReal_nonneg)
  · exact radial_tendsto hm hb hl hz hi
  exact fun j => (measurable_id.mul (measurable_ballMean (hm j) z)).aestronglyMeasurable

end PDEWeak.RoughMixed
