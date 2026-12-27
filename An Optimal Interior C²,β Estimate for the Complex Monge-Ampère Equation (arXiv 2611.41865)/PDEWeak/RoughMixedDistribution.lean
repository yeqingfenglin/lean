import PDEWeak.RoughMixedBounded

/-!
# The distributional mixed trace inequality before Green averaging

Truncate a nonnegative measurable representative of the density root.
Test against a fixed nonnegative smooth function and let the truncation
level increase. The potential only needs to be continuous on the open ball.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
open Filter Metric Set MeasureTheory InteriorCMA
open scoped Topology ComplexOrder ContDiff ENNReal
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
noncomputable section
namespace PDEWeak
variable {n : ℕ} {o : ComplexModel n} {u f φ : ComplexModel n → ℝ}
  {M : Herm n}
local notation "X" => ComplexModel n

/-- A nonnegative measurable representative for the monotone truncations. -/
theorem BTSolution.root_representative
    (h : BTSolution (interiorBall o) u f) (hn : 2 ≤ n)
    (hi : IntegrableOn (root f) (ball o 2) volume) :
    ∃ p : X → ℝ, Measurable p ∧ (∀ x, 0 ≤ p x) ∧
      (root f =ᵐ[volume.restrict (ball o 2)] p) ∧
      (∀ᵐ x ∂volume.restrict (ball o 2), p x ^ n ≤ f x) := by
  have hm := hi.aestronglyMeasurable.aemeasurable
  let p (x : X) := max 0 (hm.mk (root f) x)
  have hp : Measurable p := measurable_const.max hm.measurable_mk
  have hp0 (x : X) : 0 ≤ p x := le_max_left _ _
  have heq : root f =ᵐ[volume.restrict (ball o 2)] p := by
    filter_upwards [hm.ae_eq_mk,h.nonnegative] with x hx hfx
    unfold p
    rw [← hx,max_eq_right (show 0 ≤ root f x from Real.rpow_nonneg hfx _)]
  have hle : ∀ᵐ x ∂volume.restrict (ball o 2), p x ^ n ≤ f x := by
    filter_upwards [heq,h.nonnegative] with x hx hfx
    rw [← hx,root,Real.rpow_inv_natCast_pow hfx (by omega)]
  exact ⟨p,hp,hp0,heq,hle⟩

theorem BTSolution.root_integrable
    (h : BTSolution (interiorBall o) u f) (hn : 2 ≤ n)
    (hf : IntegrableOn f (ball o 2) volume) :
    IntegrableOn (root f) (ball o 2) volume := by
  let _ : IsFiniteMeasure (volume.restrict (ball o 2)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hi := integrable_norm_rpow_of_le hf.1 (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹)
    zero_le_one (inv_le_one_of_one_le₀ hn') (by simpa using hf.norm)
  apply hi.congr
  filter_upwards [h.nonnegative] with x hx
  rw [Real.norm_of_nonneg hx]
  rfl

/-- The argument only needs integrability of the density root. -/
theorem BTSolution.mixed_distribution_of_root_integrable
    (h : BTSolution (interiorBall o) u f)
    (hn : 2 ≤ n) (hd : ContinuousOn u (ball o 2))
    (hr : IntegrableOn (root f) (ball o 2) volume)
    (hM : M.PosDef) (hdet : M.det = 1)
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ ball o 2) (hnn : ∀ x, 0 ≤ φ x) :
    (n:ℝ) * (∫ z, root f z * φ z) ≤ ∫ z, u z * (M * complexHessian φ z).trace.re := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨p,hp,hp0,heq,hle⟩ := h.root_representative hn hr
  let q (j : ℕ) (x : X) := min (p x) (j:ℝ)
  have hq (j : ℕ) : Measurable (q j) := hp.min measurable_const
  have hq0 (j : ℕ) (x : X) : 0 ≤ q j x := le_min (hp0 x) (Nat.cast_nonneg j)
  have hq1 (j : ℕ) (x : X) : q j x ≤ p x := min_le_left _ _
  have hq2 (j : ℕ) (x : X) : q j x ∈ Icc 0 (j:ℝ) := ⟨hq0 j x,min_le_right _ _⟩
  have test (v : X → ℝ) : (∫ z in ball o 2, v z * φ z) = ∫ z, v z * φ z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport (mt (@hs z) hz),mul_zero])
  have hi : IntegrableOn (fun z => p z * φ z) (ball o 2) volume :=
    (show IntegrableOn p (ball o 2) volume from hr.congr heq).mul_continuousOn_of_subset hφ.continuous.continuousOn
      measurableSet_ball (isCompact_closedBall _ _) ball_subset_closedBall
  have ht : Tendsto (fun j => ∫ z in ball o 2, q j z * φ z) atTop
      (𝓝 (∫ z in ball o 2, root f z * φ z)) := by
    refine tendsto_integral_of_dominated_convergence _ ?_ hi ?_ ?_
    · intro j
      exact ((hq j).mul hφ.continuous.measurable).aestronglyMeasurable
    · intro j
      filter_upwards with z
      rw [Real.norm_of_nonneg (mul_nonneg (hq0 j z) (hnn z))]
      exact mul_le_mul_of_nonneg_right (hq1 j z) (hnn z)
    · filter_upwards [heq] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (p z))] with j hj
      rw [hz, show q j z = p z from min_eq_left hj]
  rw [← test]
  apply le_of_tendsto (ht.const_mul (n:ℝ))
  filter_upwards with j
  rw [test]
  refine RoughMixed.bounded_distribution h hn hd (hq j) (hq2 j) ?_ hM hdet hφ hs hnn
  filter_upwards [hle] with z hz
  exact (pow_le_pow_left₀ (hq0 j z) (hq1 j z) _).trans hz

/-- The distributional mixed Monge–Ampère inequality of Section 2
against a constant positive Hermitian matrix of determinant one.
Only integrability of the Bedford–Taylor density is required. -/
theorem BTSolution.mixed_distribution (h : BTSolution (interiorBall o) u f)
    (hn : 2 ≤ n) (hd : ContinuousOn u (ball o 2))
    (hf : IntegrableOn f (ball o 2) volume)
    (hM : M.PosDef) (hdet : M.det = 1)
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ ball o 2) (hnn : ∀ x, 0 ≤ φ x) :
    (n:ℝ) * (∫ z, root f z * φ z) ≤ ∫ z, u z * (M * complexHessian φ z).trace.re := by
  exact h.mixed_distribution_of_root_integrable hn hd (h.root_integrable hn hf) hM hdet hφ hs hnn

end PDEWeak
