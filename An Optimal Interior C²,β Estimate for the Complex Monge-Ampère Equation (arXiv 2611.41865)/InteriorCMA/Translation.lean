import InteriorCMA.Iteration
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
/-!
# A first difference estimate for the ball average

The common inner ball cancels when two unit balls are compared. This
gives a direct estimate on second differences without differentiating a
regularization twice.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
open MeasureTheory Metric Set Filter
open PshLines.FirstPass (ComplexModel)
open scoped Pointwise Topology
namespace InteriorCMA

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem shell_bound (z : E) {d : ℝ} (hd : 0 ≤ d)
    (hi : closedBall (0:E) (1-d) ⊆ closedBall z 1) :
    volume.real (closedBall z 1 \ closedBall (0:E) (1-d)) ≤
      ((Module.finrank ℝ E : ℝ)+1)*d*volume.real (closedBall (0:E) 1) := by
  have htop : (volume : Measure E) (closedBall z 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  rw [measureReal_sdiff hi measurableSet_closedBall htop,
    Measure.addHaar_real_closedBall _ z zero_le_one,
    Measure.addHaar_real_closedBall _ (0:E) zero_le_one, one_pow, one_mul]
  let m := Module.finrank ℝ E
  rcases le_total d 1 with h | h
  · rw [Measure.addHaar_real_closedBall _ _ (sub_nonneg.mpr h), ← one_sub_mul]
    apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    have hh := abs_pow_sub_pow_le 1 (1-d) m
    rw [one_pow, sub_sub_cancel, abs_of_nonneg hd, abs_one, abs_of_nonneg (sub_nonneg.mpr h),
      max_eq_left (by linarith : 1-d ≤ 1), one_pow, mul_one] at hh
    change 1-(1-d)^m ≤ ((m:ℝ)+1)*d
    linarith [le_abs_self (1-(1-d)^m)]
  · apply (sub_le_self _ measureReal_nonneg).trans
    apply le_mul_of_one_le_left measureReal_nonneg
    exact one_le_mul_of_one_le_of_one_le (by simp) h

theorem average_translate {w : E → ℝ} {v : E} {B : ℝ} (hw : Continuous w)
    (hB : 0 ≤ B) (hb : ∀ y ∈ closedBall (0:E) 1 ∪ closedBall v 1, |w y| ≤ B) :
    |(⨍ y in closedBall (0:E) 1, w (v+y)) - (⨍ y in closedBall (0:E) 1, w y)| ≤
      2*B*((Module.finrank ℝ E : ℝ)+1)*‖v‖ := by
  let S := closedBall (0:E) 1
  let D := closedBall (0:E) (1-‖v‖)
  have hpos : 0 < volume.real S :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  have hsub : D ⊆ S := closedBall_subset_closedBall (sub_le_self _ (norm_nonneg _))
  have hsub' : D ⊆ closedBall v 1 := by
    intro y hy
    apply mem_closedBall.mpr
    have ht := dist_triangle_right y v 0
    rw [dist_zero_right v] at ht
    linarith [mem_closedBall.mp hy]
  have aux (z : E) (hz : z = 0 ∨ z = v) (hi : D ⊆ closedBall z 1) :
      |(∫ y in closedBall z 1, w y) - (∫ y in D, w y)| ≤
        B * (((Module.finrank ℝ E : ℝ)+1)*‖v‖*volume.real S) := by
    have hiw : IntegrableOn w (closedBall z 1) volume :=
      ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hw.continuousOn
    rw [← setIntegral_sdiff measurableSet_closedBall hiw hi, ← Real.norm_eq_abs]
    apply le_trans _ (mul_le_mul_of_nonneg_left (shell_bound z (norm_nonneg v) hi) hB)
    apply norm_setIntegral_le_of_norm_le_const (lt_of_le_of_lt
      (measure_mono sdiff_subset) measure_closedBall_lt_top)
    intro y hy
    rw [Real.norm_eq_abs]
    apply hb
    rcases hz with rfl | rfl
    · exact Or.inl hy.1
    · exact Or.inr hy.1
  have htr := (measurePreserving_add_left (volume : Measure E) v).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft v).measurableEmbedding w (closedBall v 1)
  have hpre : (fun y => v+y) ⁻¹' closedBall v 1 = S := by
    ext y
    simp [S, mem_closedBall, dist_eq_norm]
  rw [hpre] at htr
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  change |(volume.real S)⁻¹ * (∫ y in S, w (v+y)) -
    (volume.real S)⁻¹ * (∫ y in S, w y)| ≤ _
  rw [htr, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos]
  have hz := aux 0 (Or.inl rfl) hsub
  have hv := aux v (Or.inr rfl) hsub'
  change |(∫ y in S, w y) - (∫ y in D, w y)| ≤ _ at hz
  rw [abs_le] at hz hv ⊢
  constructor <;> linarith


private theorem shift_average {u : E → ℝ} (hu : Continuous u) (s : ℝ) (x a v : E) (d : ℝ) :
    (⨍ z in closedBall (0:E) 1, u (x+s • (a+z)+v) - u (x+s • (a+z)) - d) =
      ballMean u s (x+s • a+v) - ballMean u s (x+s • a) - d := by
  have h₁ : IntegrableOn (fun z => u (x+s • (a+z)+v)) (closedBall (0:E) 1) volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
  have h₂ : IntegrableOn (fun z => u (x+s • (a+z))) (closedBall (0:E) 1) volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
  have h₃ := integrableOn_const (C := d)
    (show (volume : Measure E) (closedBall 0 1) ≠ ⊤ from measure_closedBall_lt_top.ne)
  have hpos : 0 < volume.real (closedBall (0:E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  have hi₁₂ : IntegrableOn (fun z => u (x+s • (a+z)+v) - u (x+s • (a+z)))
      (closedBall (0:E) 1) volume := h₁.sub h₂
  unfold ballMean
  rw [setAverage_eq, setAverage_eq, setAverage_eq, integral_sub hi₁₂ h₃,
    integral_sub h₁ h₂, setIntegral_const]
  simp_rw [smul_eq_mul, smul_add, ← add_assoc, add_right_comm (x+s • a) _ v]
  field_simp

theorem ball_mixed {u : E → ℝ} {α K t h s : ℝ} {o x y v : E}
    (hu : Continuous u) (hg : GradientBound u (ball o 2) α K) (hα : 0 ≤ α) (hK : 0 ≤ K)
    (ht : 0 < t) (ht1 : t ≤ 1/2) (hs : s ∈ Ioo (0:ℝ) t)
    (hx : x ∈ closedBall o (1/2)) (hh : 0 < h) (hht : h ≤ t/2)
    (hxy : dist y x ≤ t) (hv : ‖v‖ = 1) :
    |s*((ballMean u s (y+h • v)-ballMean u s y) -
       (ballMean u s (x+h • v)-ballMean u s x))| ≤
      2*(K*(5/2*t)^α*h)*((Module.finrank ℝ E:ℝ)+1)*dist y x := by
  let a := s⁻¹ • (y-x)
  let d := fderiv ℝ u x (h • v)
  let w (z : E) := u (x+s • z + h • v) - u (x+s • z) - d
  have hs0 := hs.1
  have he : x+s • a = y := by
    unfold a
    rw [smul_inv_smul₀ hs0.ne']
    abel
  have hin : closedBall x (5/2*t) ⊆ ball o 2 := by
    intro z hz
    apply mem_ball.mpr
    linarith [mem_closedBall.mp hx, mem_closedBall.mp hz, dist_triangle z x o]
  have hx' := hin (mem_closedBall_self (by positivity))
  have hb (z) (hz : z ∈ closedBall (0:E) 1 ∪ closedBall a 1) :
      |w z| ≤ K*(5/2*t)^α*h := by
    have hz' : dist (x+s • z) x ≤ 2*t := by
      rcases hz with hz | hz
      · have hmem := shifted_mem (x := x) hs hz
        linarith [mem_closedBall.mp hmem]
      · have hdist : dist (x+s • z) (x+s • a) ≤ s := by
          rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hs0.le]
          exact mul_le_of_le_one_right hs0.le (mem_closedBall.mp hz)
        rw [he] at hdist
        linarith [hs.2, dist_triangle (x+s • z) y x]
    have hstep := step_distance (x+s • z) hh.le hv
    have hrem := (convex_closedBall x (5/2*t)).norm_image_sub_le_of_norm_fderiv_le'
      (fun p hp => hg.diff p (hin hp))
      (fun p hp => (hg.holder x hx' p (hin hp)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (mem_closedBall.mp hp) hα) hK))
      (mem_closedBall.mpr (by linarith : dist (x+s • z) x ≤ 5/2*t))
      (mem_closedBall.mpr (by linarith [dist_triangle (x+s • z+h • v) (x+s • z) x] :
        dist (x+s • z+h • v) x ≤ 5/2*t))
    rw [← dist_eq_norm (x+s • z+h • v) (x+s • z), hstep, Real.norm_eq_abs,
      add_sub_cancel_left] at hrem
    exact hrem
  have hmain := average_translate (w := w) (v := a) (by unfold w; fun_prop)
    (by positivity) hb
  have hzero := shift_average hu s x 0 (h • v) d
  simp only [zero_add, smul_zero, add_zero] at hzero
  unfold w at hmain
  rw [shift_average hu s x a (h • v) d, he, hzero, sub_sub_sub_cancel_right] at hmain
  have han : s*‖a‖ ≤ dist y x := by
    rw [← Real.norm_of_nonneg hs0.le, ← norm_smul, smul_inv_smul₀ hs0.ne',
      ← dist_eq_norm]
  rw [abs_mul, abs_of_pos hs0]
  apply (mul_le_mul_of_nonneg_left hmain hs0.le).trans
  rw [mul_left_comm s]
  exact mul_le_mul_of_nonneg_left han (by positivity)


theorem green_mixed {u : E → ℝ} {α K t h : ℝ} {o x y v : E}
    (hu : Continuous u) (hg : GradientBound u (ball o 2) α K) (hα : 0 ≤ α) (hK : 0 ≤ K)
    (ht : 0 < t) (ht1 : t ≤ 1/2) (hx : x ∈ closedBall o (1/2))
    (hh : 0 < h) (hht : h ≤ t/2) (hxy : dist y x ≤ t) (hv : ‖v‖ = 1) :
    |(green u t (y+h • v)-green u t y) - (green u t (x+h • v)-green u t x)| ≤
    (4*K*(5/2:ℝ)^α*((Module.finrank ℝ E:ℝ)+1)) * (t^(-(1-α))*h*dist y x) := by
  let B := 2*(K*(5/2*t)^α*h)*((Module.finrank ℝ E:ℝ)+1)*dist y x
  let F (s : ℝ) := (s*ballMean u s (y+h • v)-s*ballMean u s y) -
    (s*ballMean u s (x+h • v)-s*ballMean u s x)
  have hi : IntervalIntegrable F volume 0 t :=
    ((radial_integrable hu _ _).sub (radial_integrable hu _ _)).sub
      ((radial_integrable hu _ _).sub (radial_integrable hu _ _))
  have hbound : |∫ s in (0:ℝ)..t, F s| ≤ t*B := by
    apply (intervalIntegral.abs_integral_le_integral_abs ht.le).trans
    have hB : IntervalIntegrable (fun _ => B) volume 0 t :=
      continuous_const.intervalIntegrable _ _
    have hb := intervalIntegral.integral_mono_on_of_le_Ioo ht.le hi.abs hB (by
      intro s hs
      have h' := ball_mixed hu hg hα hK ht ht1 hs hx hh hht hxy hv
      simp only [mul_sub] at h'
      exact h')
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hb
  have he : (green u t (y+h • v)-green u t y) - (green u t (x+h • v)-green u t x) =
      (2/t^2) * ∫ s in (0:ℝ)..t, F s := by
    have i1 : IntervalIntegrable (fun s => s*ballMean u s (y+h • v)-s*ballMean u s y)
        volume 0 t := (radial_integrable hu _ _).sub (radial_integrable hu _ _)
    have i2 : IntervalIntegrable (fun s => s*ballMean u s (x+h • v)-s*ballMean u s x)
        volume 0 t := (radial_integrable hu _ _).sub (radial_integrable hu _ _)
    unfold green F
    rw [intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_sub (radial_integrable hu _ _) (radial_integrable hu _ _),
      intervalIntegral.integral_sub (radial_integrable hu _ _) (radial_integrable hu _ _)]
    ring
  rw [he, abs_mul, abs_of_pos (by positivity : 0 < 2/t^2)]
  apply (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 2/t^2)).trans
  unfold B
  rw [show -(1-α) = α-1 by ring, Real.rpow_sub_one ht.ne',
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 5/2) ht.le]
  exact le_of_eq (by field_simp; ring)


/-- A quantitative replacement for the estimate obtained by integrating
(2.5). Only qualitative C² regularity of the means is an input. -/
theorem green_real_smoothing {u : E → ℝ} {α K : ℝ} {o : E}
    (hu : Continuous u) (hg : GradientBound u (ball o 2) α K) (hα : 0 ≤ α) (hK : 0 ≤ K)
    (hG : ∀ t, 0 < t → t ≤ 1/2 → ∀ z ∈ ball o 1, ContDiffAt ℝ 2 (green u t) z) :
    RealSmoothing (green u) o (1-α)
      (4*K*(5/2:ℝ)^α*((Module.finrank ℝ E:ℝ)+1)) := by
  intro t ht ht1 x hx
  have hx' : x ∈ ball o 1 := closedBall_subset_ball (by norm_num) hx
  let F := green u t
  let B := 4*K*(5/2:ℝ)^α*((Module.finrank ℝ E:ℝ)+1)
  have hB : 0 ≤ B := by unfold B; positivity
  have hd : ContDiffAt ℝ 2 F x := hG t ht ht1 x hx'
  have hlip (y : E) (hy : y ∈ ball o 1) (hxy : dist y x ≤ t) :
      ‖fderiv ℝ F y - fderiv ℝ F x‖ ≤ B*t^(-(1-α))*dist y x := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    have h₁ := (((hG t ht ht1 y hy).differentiableAt
      (by norm_num)).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
    have h₂ := ((hd.differentiableAt
      (by norm_num)).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
    rw [_root_.sub_apply]
    apply le_of_tendsto (h₁.sub h₂).norm
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds (half_pos ht)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))] with h hh hh'
    have hh0 : 0 < h := hh
    have hm := green_mixed hu hg hα hK ht ht1 hx hh0 hh'.le hxy hv
    change ‖h⁻¹ • (green u t (y+h • v)-green u t y) -
      h⁻¹ • (green u t (x+h • v)-green u t x)‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hh0).le, Real.norm_eq_abs,
      inv_mul_le_iff₀ hh0]
    apply hm.trans
    unfold B
    exact le_of_eq (by ring)
  refine ⟨hd,?_⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have h₃ := ((((hd.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.hasLineDerivAt v)).tendsto_slope_zero_right
  apply le_of_tendsto h₃.norm
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds ht).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))] with h hh hh'
  have hh0 : 0 < h := hh
  have hdist := step_distance x hh0.le hv
  have hy : x+h • v ∈ ball o 1 := by
    apply mem_ball.mpr
    linarith [mem_closedBall.mp hx, dist_triangle (x+h • v) x o]
  have h' := hlip _ hy (hdist.trans_le hh'.le)
  rw [hdist] at h'
  change ‖h⁻¹ • (fderiv ℝ F (x+h • v) - fderiv ℝ F x)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hh0).le, inv_mul_le_iff₀ hh0]
  exact h'.trans_eq (mul_comm _ _)


/-- The finite gain on a physical subball for the original solution,
using only the qualitative Green identities on its dilates. -/
theorem holder_iteration {n : ℕ} {α β K L m : ℝ}
    (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hK : 0 < K) (hm : 0 < m) (M : ℝ)
    (hL : 0 ≤ L) :
    ∃ r η D : ℝ, 0 < r ∧ r ≤ 2 ∧ 1-β/((n:ℝ)*(2+β)-1) < η ∧ η ≤ 1 ∧ 0 < D ∧
    ∀ u g : ComplexModel n → ℝ, GradientBound u (ball 0 2) α K →
      Continuous g → (∀ z ∈ ball 0 2, m ≤ g z ∧ g z ≤ M) →
      (∀ x ∈ ball 0 2, ∀ y ∈ ball 0 2, g x ^ n - g y ^ n ≤ L * dist y x ^ β) →
      (∀ j, GreenLaws 0 (zoom 0 (radius j) u) (fun z => g (radius j • z))) →
      GradientBound u (ball 0 r) η D := by
  let R (η A : ℝ) := 4 * |A| * (5/2:ℝ)^η*((Module.finrank ℝ (ComplexModel n):ℝ)+1)
  have hR (η A : ℝ) : 0 ≤ R η A := by unfold R; positivity
  obtain ⟨j,η,D,hη,hη1,hD,h⟩ := reach_high_exponent hn hα hα1 hβ hβ1 hK hm M hL hR
  have hr := radius_pos j
  refine ⟨radius j*2,η,(radius j)⁻¹^(-(1-η))*D, by positivity,
    by linarith [radius_le j],hη,hη1,by positivity,?_⟩
  intro u g grad hg hv hf laws
  have hdata : BootstrapData u g α β K m M L R := by
    refine ⟨grad,hg,hv,hf,laws,?_⟩
    intro k a A ha _ hA hgrad
    unfold R
    rw [abs_of_pos hA]
    exact green_real_smoothing (laws k).continuous hgrad
      ((alpha_positive hn hα).le.trans ha) hA.le (laws k).smooth
  have hzoom := h u g hdata
  have h₁ : GradientBound (zoom 0 (radius j) u)
      (ball 0 ((radius j)⁻¹ * (radius j*2))) η D := by
    rwa [inv_mul_cancel_left₀ hr.ne']
  have h₂ := GradientBound.zoom (inv_pos.mpr hr) h₁
  rw [zoom_twice, mul_inv_cancel₀ hr.ne', show zoom 0 1 u = u by ext x; simp [zoom]] at h₂
  exact h₂

end InteriorCMA
