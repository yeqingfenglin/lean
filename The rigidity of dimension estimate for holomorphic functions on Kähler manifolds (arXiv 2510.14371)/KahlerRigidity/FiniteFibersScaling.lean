import KahlerRigidity.FiniteFibersValence

/-!
# Sharp multiplicity bounds using rescaled weights

A uniform estimate on the Jacobian integrals at arbitrarily small
scales bounds the regular multiplicity, with no loss in the constant.
The weight can have unbounded support.
-/

noncomputable section
set_option autoImplicit false

open PoincareMT Filter Set MeasureTheory TopologicalSpace
open scoped Manifold Bundle Topology ENNReal

namespace KahlerRigidity.CheegerColding.HolomorphicImage

variable {n k : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ,E)
variable {F : X → Fin n → ℂ}

/-- A target weight centered at z at scale r. -/
def rescaleWeight (W : E → ℝ≥0∞) (z : E) (r : ℝ) (y : E) : ℝ≥0∞ :=
  W (r⁻¹ • (y - z))

theorem rescaleWeight_measurable {W : E → ℝ≥0∞} (hw : Measurable W)
    (z : E) (r : ℝ) : Measurable (rescaleWeight W z r) :=
  hw.comp (show Measurable (fun y : E => r⁻¹ • (y - z)) from by fun_prop)

private theorem scaled_integral {W : E → ℝ≥0∞} (hw : Measurable W)
    {r : ℝ} (hr : 0 < r) (z : E) :
    (∫⁻ x : E, W (r • x + z)) = ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| *
      ∫⁻ y, W y := by
  let g (y : E) := W (y + z)
  have hg : Measurable g := hw.comp (measurable_id.add measurable_const)
  change (∫⁻ x : E, g (r • x)) = _
  rw [← lintegral_map hg (measurable_const_smul r),Measure.map_addHaar_smul _ hr.ne',
    lintegral_smul_measure]
  have he : (∫⁻ y, g y) = ∫⁻ y, W y :=
    (measurePreserving_add_right volume z).lintegral_comp hw
  rw [he]
  rfl

namespace RegularAtlas

variable (A : RegularAtlas F)

theorem scaled_mass (hf : MDifferentiable Iₙ Iₙ F) {W : E → ℝ≥0∞} (hw : Measurable W)
    {r : ℝ} (hr : 0 < r) (z : E) :
    (∫⁻ x : E, multiplicity F (r • x + z) * W x) =
      ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| * A.mass (rescaleWeight W z r) := by
  have hw' := rescaleWeight_measurable hw z r
  rw [A.mass_eq hf hw',← scaled_integral (W := fun y => multiplicity F y * rescaleWeight W z r y)
    ((A.multiplicity_measurable hf).mul hw') hr z]
  simp [rescaleWeight,inv_smul_smul₀ hr.ne']

/-- A bound for masses tested against a single weight at small scales
transfers to a bound on the average of the full multiplicity. -/
theorem scaled_average (hf : MDifferentiable Iₙ Iₙ F) {W : E → ℝ≥0∞} (hw : Measurable W)
    {r : ℝ} (hr : 0 < r) {z : E} {N : ℕ}
    (hm : A.mass (rescaleWeight W z r) ≤
      (N : ℝ≥0∞) * ∫⁻ y, rescaleWeight W z r y) :
    (∫⁻ x : E, multiplicity F (r • x + z) * W x) ≤ (N : ℝ≥0∞) * ∫⁻ y, W y := by
  rw [A.scaled_mass hf hw hr z]
  refine le_trans (mul_le_mul_right hm _) (le_of_eq ?_)
  rw [mul_left_comm,← scaled_integral (rescaleWeight_measurable hw z r) hr z]
  simp [rescaleWeight,inv_smul_smul₀ hr.ne']

theorem regular_fiber_bound_of_weight (hf : MDifferentiable Iₙ Iₙ F)
    {W : E → ℝ≥0∞} (hw : Measurable W)
    (hp : (∫⁻ y, W y) ≠ 0) (hfin : (∫⁻ y, W y) ≠ ∞)
    {z : E} {N : ℕ}
    (h : ∀ R > (0 : ℝ), ∃ r > (0 : ℝ), r ≤ R ∧ A.mass (rescaleWeight W z r) ≤
      (N : ℝ≥0∞) * ∫⁻ y, rescaleWeight W z r y) :
    (regular F ∩ F ⁻¹' {z}).Finite ∧ (regular F ∩ F ⁻¹' {z}).ncard ≤ N := by
  refine GrowthFieldGenerators.finite_ncard_of_lists fun {k} a ha => ?_
  have hnear := multiplicity_ge_near hf (z := z) (a := fun i => (a i).val)
    (fun i => (a i).2.2) (fun i => (a i).2.1) (Subtype.val_injective.comp ha)
  obtain ⟨R,hR,hB⟩ := Metric.mem_nhds_iff.mp hnear
  have loc (j : ℕ) : (∫⁻ x in Metric.ball (0 : E) (j : ℝ), (k : ℝ≥0∞) * W x) ≤
      (N : ℝ≥0∞) * ∫⁻ y, W y := by
    obtain ⟨r,hr,hsmall,hm⟩ := h (R / (j + 1 : ℝ)) (by positivity)
    refine le_trans ?_ (A.scaled_average hf hw hr hm)
    refine le_trans (setLIntegral_mono' Metric.isOpen_ball.measurableSet ?_)
      (setLIntegral_le_lintegral _ _)
    intro x hx
    have hnorm : ‖x‖ < (j : ℝ) := by simpa only [Metric.mem_ball,dist_zero_right] using hx
    have hmem : r • x + z ∈ Metric.ball z R := by
      rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith : ‖x‖ < (j : ℝ) + 1) hr)
        ((le_div_iff₀ (by positivity : 0 < (j : ℝ) + 1)).mp hsmall)
    exact mul_le_mul_left (hB hmem) _
  have hle : (k : ℝ≥0∞) * (∫⁻ y, W y) ≤ (N : ℝ≥0∞) * ∫⁻ y, W y := by
    rw [← lintegral_const_mul _ hw]
    have hm : Monotone (fun j : ℕ => Metric.ball (0 : E) (j : ℝ)) :=
      fun _ _ h => Metric.ball_subset_ball (Nat.cast_le.mpr h)
    have he := setLIntegral_iUnion_of_directed (μ := volume)
      (fun x => (k : ℝ≥0∞) * W x) hm.directed_le
    rw [Metric.iUnion_ball_nat,Measure.restrict_univ] at he
    rw [he]
    exact iSup_le loc
  exact_mod_cast (ENNReal.mul_le_mul_iff_left hp hfin).mp hle

end RegularAtlas

end KahlerRigidity.CheegerColding.HolomorphicImage
