import CheegerColding.BlowDownWeakVolume

/-!
# Independence of the approximating Euclidean coordinates
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding.BlowDown

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {m j : ℕ} {r : ℕ → Ioi (0 : ℝ)} {f : ℕ → Flat j → X}
    {a b : ℕ → X → Flat j}

/-- Measurable inverse coordinates with no rate requirement. -/
structure Coordinates (r : ℕ → Ioi (0:ℝ)) (f : ℕ → Flat j → X) (a : ℕ → X → Flat j) :
    Prop where
  measurable : ∀ i, Measurable (a i)
  close : ∀ R : ℝ, 0 < R → ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
    ∀ y : X, dist (f i 0) y ≤ (r i).val * R →
      ‖a i y‖ ≤ R+1 ∧ dist y (f i (a i y)) < (r i).val * δ

theorem Coordinates.compare (ha : Coordinates r f a) (hb : Coordinates r f b)
    (h : Approximates (0 : Flat j) r f) {R : ℝ} (hR : 0 < R)
    {G : Flat j → ℝ} (hG : Continuous G) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ y ∈ ball (f i 0) ((r i).val * R), ‖a i y‖ ≤ R+1 ∧
      ‖b i y‖ ≤ R+1 ∧ ‖G (a i y) - G (b i y)‖ ≤ ε := by
  have hu := (isCompact_closedBall (0 : Flat j) (R+1)).uniformContinuousOn_of_continuous
    hG.continuousOn
  obtain ⟨δ,hδ,hδ'⟩ := Metric.uniformContinuousOn_iff.mp hu _ he
  have hd : 0 < δ/3 := by positivity
  filter_upwards [ha.close R hR _ hd,hb.close R hR _ hd,
    h (R+1) (by positivity) _ hd] with i ha' hb' hi y hy
  have hx : dist (f i 0) y ≤ (r i).val * R := by rw [dist_comm]; exact (mem_ball.mp hy).le
  obtain ⟨h₁,h₂⟩ := ha' _ hx
  obtain ⟨h₃,h₄⟩ := hb' _ hx
  refine ⟨h₁,h₃,?_⟩
  have h₅ := (abs_le.mp (hi.distortion (a i y) (b i y)
    (by rwa [dist_zero_right]) (by rwa [dist_zero_right]))).1
  have h₆ : dist (f i (a i y)) (f i (b i y)) / (r i).val < 2 * (δ/3) :=
    (div_lt_iff₀ (r i).property).mpr ((dist_triangle_left _ _ y).trans_lt
      (by linarith only [h₂,h₄]))
  rw [← dist_eq_norm]
  exact (hδ' _ (mem_closedBall_zero_iff.mpr h₁) _ (mem_closedBall_zero_iff.mpr h₃)
    (by linarith only [h₅,h₆])).le

omit [MetricSpace X] in
theorem normalized_integral_bound {μ : Measure X} {s : Set X} {u v : X → ℝ}
    {M ε B d : ℝ} (hs : MeasurableSet s) (hf : μ s ≠ ⊤)
    (hu : Measurable u) (hv : Measurable v) (he : 0 ≤ ε) (hd : 0 ≤ d)
    (hm : μ.real s / d ≤ B)
    (h : ∀ y ∈ s, ‖u y‖ ≤ M ∧ ‖v y‖ ≤ M ∧ ‖u y - v y‖ ≤ ε) :
    dist (d⁻¹ * ∫ y in s, u y ∂μ) (d⁻¹ * ∫ y in s, v y ∂μ) ≤ ε * B := by
  let _ : IsFiniteMeasure (μ.restrict s) := ⟨by rw [Measure.restrict_apply_univ]; exact hf.lt_top⟩
  have h' : ∀ᵐ y ∂μ.restrict s, ‖u y‖ ≤ M ∧ ‖v y‖ ≤ M ∧ ‖u y - v y‖ ≤ ε :=
    (ae_restrict_mem hs).mono h
  have hu' := Integrable.of_bound hu.aestronglyMeasurable M (h'.mono fun _ h => h.1)
  have hv' := Integrable.of_bound hv.aestronglyMeasurable M (h'.mono fun _ h => h.2.1)
  have ht := norm_integral_le_of_norm_le_const (μ := μ.restrict s)
    (f := fun y => u y - v y) (C := ε) (h'.mono fun _ h => h.2.2)
  rw [measureReal_restrict_apply_univ] at ht
  rw [dist_eq_norm,← mul_sub,← integral_sub hu' hv',norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr hd)]
  refine (mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hd)).trans ?_
  rw [mul_left_comm,inv_mul_eq_div]
  exact mul_le_mul_of_nonneg_left hm he

variable [BorelSpace X]

/-- The projections can be fixed in advance, independently of the
volume convergence proof. -/
theorem Approximates.weakVolume_of_coordinates (h : Approximates (0 : Flat j) r f)
    (M : RicciModel m 0 X) (ha : Coordinates r f a) :
    WeakVolume M.volume r f a := by
  let _ := M.proper
  obtain ⟨b,hb,hb',hvol⟩ := h.weakVolume M
  intro R hr G hG hs
  obtain ⟨P,hP⟩ := (isCompact_closedBall (0 : Flat j) (R+1)).exists_bound_of_continuousOn
    hG.continuousOn
  have hm := h.normalized_mass M 0 hr (s := fun _ => R) tendsto_const_nhds
  rw [Metric.tendsto_nhds]
  intro ε he
  have hp : 0 < R^j+1 := by positivity
  let δ := (ε/2)/(R^j+1)
  have hd : 0 < δ := div_pos (half_pos he) hp
  filter_upwards [ha.compare ⟨hb,hb'⟩ h hr hG hd,
    hm.eventually (gt_mem_nhds (lt_add_one _)),
    (Metric.tendsto_nhds.mp (hvol R hr G hG hs)) _ (half_pos he)] with i hi hm' ht
  refine (dist_triangle _ _ _).trans_lt
    ((add_lt_add_of_le_of_lt ?_ ht).trans_eq (add_halves ε))
  simp only [mul_one]
  refine le_trans (normalized_integral_bound (M := P) measurableSet_ball measure_ball_lt_top.ne
    (hG.measurable.comp (ha.measurable i)) (hG.measurable.comp (hb i))
    hd.le measureReal_nonneg (le_of_lt hm') ?_) (div_mul_cancel₀ _ hp.ne').le
  intro y hy
  obtain ⟨h₁,h₂,h₃⟩ := hi _ hy
  exact ⟨hP _ (mem_closedBall_zero_iff.mpr h₁),hP _ (mem_closedBall_zero_iff.mpr h₂),h₃⟩

end CheegerColding.BlowDown
