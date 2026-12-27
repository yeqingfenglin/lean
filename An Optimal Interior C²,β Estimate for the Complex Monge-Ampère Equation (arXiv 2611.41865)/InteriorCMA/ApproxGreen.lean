import InteriorCMA.GreenLocal

/-!
# Approximation in the uniform C¹ norm by Green averages

The derivative of the Green average is the Banach-valued Green average
of the derivative. A common radius therefore approximates both the
potential and its derivative. A compactly supported cutoff suffices
for local applications.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Metric Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace InteriorCMA.Regularity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {o : E} {u : E → ℝ} {v : E → F}

theorem G_uniform_error (hv : UniformContinuous v) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s, 0 < s → s < δ → ∀ x, ‖G v s x - v x‖ ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp hv ε he
  refine ⟨δ,hδ,?_⟩
  intro s hs hs' x
  obtain ⟨L,hL,hproj⟩ := exists_dual_vector'' ℝ (G v s x - v x)
  change L (G v s x - v x) = ‖G v s x - v x‖ at hproj
  rw [← hproj,map_sub,G_proj hv.continuous hs.le,sub_le_iff_le_add]
  apply green_upper hs (radial_integrable (L.continuous.comp hv.continuous) _ _)
  intro r hr
  have hc := hv.continuous
  have hi : IntegrableOn (fun y => L (v (x+r • y))) (closedBall (0:E) 1) volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
  obtain ⟨y,hy,hh⟩ := exists_setAverage_le
    (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne hi
  apply hh.trans
  have hxy : dist (x+r • y) x < δ :=
    (mem_closedBall.mp (shifted_mem hr hy)).trans_lt hs'
  rw [← sub_le_iff_le_add,← map_sub]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  exact (L.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans
    (by rw [← dist_eq_norm]; exact (h hxy).le))

theorem green_C1_approx (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    ∃ (v : ℕ → E → ℝ) (r : ℕ → ℝ), (∀ j, ContDiff ℝ 2 (v j)) ∧
      Tendsto r atTop (𝓝 0) ∧ (∀ j, 0 ≤ r j) ∧
      (∀ j x, |v j x - u x| ≤ r j) ∧
      ∀ j x, ‖fderiv ℝ (v j) x - fderiv ℝ u x‖ ≤ r j := by
  let r (j : ℕ) := 1 / ((j:ℝ)+1)
  have hp (j : ℕ) : 0 < r j := by unfold r; positivity
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h0 := hc.uniformContinuous_of_continuous hu.continuous
  have h1 := (hc.fderiv ℝ).uniformContinuous_of_continuous (hu.continuous_fderiv one_ne_zero)
  choose a ha hA using fun j => G_uniform_error h0 (hp j)
  choose b hb hB using fun j => G_uniform_error h1 (hp j)
  let s (j : ℕ) := min (a j) (b j) / 2
  have hs (j : ℕ) : 0 < s j := half_pos (lt_min (ha j) (hb j))
  refine ⟨fun j => green u (s j), r, fun j => green_two hu (hs j), hr,
    fun j => (hp j).le,?_,?_⟩
  · intro j x
    have h := hA j (s j) (hs j) (by unfold s; linarith [min_le_left (a j) (b j),ha j]) x
    rwa [G_real hu.continuous (hs j).le, Real.norm_eq_abs] at h
  intro j x
  have hd := G_deriv (hu.differentiable one_ne_zero) (hu.continuous_fderiv one_ne_zero)
    (s j) x
  change ‖fderiv ℝ (green u (s j)) x - fderiv ℝ u x‖ ≤ r j
  rw [← G_real hu.continuous (hs j).le, hd.fderiv]
  exact hB j (s j) (hs j) (by unfold s; linarith [min_le_right (a j) (b j),hb j]) x

omit [MeasurableSpace E] [BorelSpace E] in
theorem extension_compact (h : ContDiffOn ℝ 1 u (ball o 2)) :
    ∃ w : E → ℝ, ContDiff ℝ 1 w ∧ HasCompactSupport w ∧ EqOn u w (closedBall o (7/4)) := by
  obtain ⟨v,hv,he⟩ := local_extension h
  let φ : ContDiffBump o := ⟨7/4,15/8,by norm_num,by norm_num⟩
  refine ⟨(φ : E → ℝ) * v,φ.contDiff.mul hv,φ.hasCompactSupport.mul_right,?_⟩
  intro y hy
  rw [Pi.mul_apply,φ.one_of_mem_closedBall hy,one_mul]
  exact he hy

end InteriorCMA.Regularity
