import PDEWeak.RoughNewtonBounded
import PDEWeak.RoughNewtonFundamental

/-!
# Transfer of the Newton potential to the Laplacian density

The difference between the Newton kernel and its regularization is
integrable on the whole space. Its L¹ norm scales exactly as the square
of the regularization radius. The resulting error bound is uniform in
the source among the bounded Green quotients. This allows passage to
the distributional limit for the actual, singular potential.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Metric Set Filter InteriorCMA
open scoped ContDiff Topology
open PshLines.FirstPass (ComplexModel)
open InteriorCMA.Annuli InteriorCMA.Poisson
noncomputable section
namespace PDEWeak.RoughNewton
variable {n : ℕ} {o : ComplexModel n} {u v w : ComplexModel n → ℝ} {B M s : ℝ}
local notation "X" => ComplexModel n
local notation "d" => Module.finrank ℝ (ComplexModel n)

theorem integrable_kernel_error (hn : 2 ≤ n) (hs : 0 < s) :
    Integrable (fun y : X => |2 * potential y - regular s y|) volume := by
  let _ : NeZero n := ⟨by omega⟩
  let m := ∫ y : X, rho n y
  have hm : 0 < m := mass_pos n
  have he : (fun y : X => 2 * potential y) = m • fundamental := by
    funext y
    rw [Pi.smul_apply, smul_eq_mul, fundamental]
    exact (mul_div_cancel₀ _ hm.ne').symm
  have hi : LocallyIntegrable (fun y : X => 2 * potential y) volume := by
    rw [he]
    exact (fundamental_locallyIntegrable hn).smul m
  have h : IntegrableOn (fun y : X => 2 * potential y - regular s y)
      (closedBall 0 s) volume :=
    (hi.sub (regular_smooth hn hs).continuous.locallyIntegrable).integrableOn_isCompact
      (isCompact_closedBall _ _)
  apply (h.integrable_of_forall_notMem_eq_zero ?_).abs
  intro y hy
  have hle : s ≤ ‖y‖ := (not_le.mp (mt mem_closedBall_zero_iff.mpr hy)).le
  rw [regular_eq hn hs hle, sub_self]

private theorem kernel_error_scale (hs : 0 < s) (y : X) :
    |2 * potential y - regular s y| =
      s^2 / s^d * |2 * potential (s⁻¹ • y) - regular 1 (s⁻¹ • y)| := by
  have he : s^2 / s^d * (2 * potential (s⁻¹ • y)) = 2 * potential y := by
    rw [potential, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.mul_rpow (by positivity) (norm_nonneg y),
      Real.rpow_sub (inv_pos.mpr hs), Real.rpow_two, Real.rpow_natCast, potential]
    field_simp
    rw [← mul_pow, mul_one_div, div_self hs.ne', one_pow, one_mul]
  have hp : s^2 / s^d * regular 1 (s⁻¹ • y) = regular s y := by
    simp [regular]
  rw [← abs_of_nonneg (by positivity : 0 ≤ s^2 / s^d), ← abs_mul, mul_sub, he, hp]

/-- The kernel error has the same quadratic scaling at every pole. -/
theorem integral_kernel_error (hs : 0 < s) (x : X) :
    (∫ y, |2 * potential (x-y) - regular s (x-y)|) =
      s^2 * ∫ y : X, |2 * potential y - regular 1 y| := by
  let _ : Measure.IsNegInvariant (volume : Measure X) :=
    ⟨(LinearIsometryEquiv.neg ℝ (E := X)).measurePreserving.map_eq⟩
  rw [integral_sub_left_eq_self (fun y : X => |2 * potential y - regular s y|) volume x]
  simp_rw [kernel_error_scale hs]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y : X => |2 * potential y - regular 1 y|) hs.le, smul_eq_mul]
  field_simp

theorem kernel_error_L1 (hn : 2 ≤ n) (x : X) :
    (∀ j, Integrable (fun y => |2 * potential (x-y) - regular (scale j) (x-y)|) volume) ∧
    Tendsto (fun j => ∫ y, |2 * potential (x-y) - regular (scale j) (x-y)|)
      atTop (𝓝 0) := by
  let _ : Measure.IsNegInvariant (volume : Measure X) :=
    ⟨(LinearIsometryEquiv.neg ℝ (E := X)).measurePreserving.map_eq⟩
  refine ⟨fun j => (integrable_kernel_error hn (scale_bounds j).1).comp_sub_left x, ?_⟩
  have hs : Tendsto scale atTop (𝓝 0) := by
    unfold scale
    simpa only [zero_div] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
      (by norm_num) (by norm_num)).div_const (8:ℝ)
  simp_rw [fun j => integral_kernel_error (scale_bounds j).1 x]
  simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul] using
    (hs.pow 2).mul_const (∫ y : X, |2 * potential y - regular 1 y|)

/-- The convolution error is uniform over the bounded continuous sources. -/
theorem potential_error (hn : 2 ≤ n) (hs : 0 < s) (hM : 0 ≤ M) (hc : Continuous v)
    (hv : ∀ z ∈ ball o (3/2), 0 ≤ v z ∧ v z ≤ M) (x : X) :
    dist (newtonPotential o v x) (conv (regular s) (mask o v) x) ≤
      M * ∫ y, |2 * potential (x-y) - regular s (x-y)| := by
  let _ : Measure.IsNegInvariant (volume : Measure X) :=
    ⟨(LinearIsometryEquiv.neg ℝ (E := X)).measurePreserving.map_eq⟩
  have hm := mask_cont o hc
  have hi := integrable_potential hn hM x hm.aestronglyMeasurable
    (Eventually.of_forall (source_bound hM hv)) (mask_support _ _)
  have hj : Integrable (fun y => mask o v y * regular s (x-y)) volume :=
    (hm.mul ((regular_smooth hn hs).continuous.comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (cutoff o).hasCompactSupport.mul_right.mul_right
  simp only [newtonPotential, conv, smul_eq_mul, Real.dist_eq]
  rw [← integral_sub hi hj, ← Real.norm_eq_abs, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (((integrable_kernel_error hn hs).comp_sub_left x).const_mul M)
  filter_upwards with y
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (source_bound hM hv y) (abs_nonneg _)

/-- Transfer the actual potential by first choosing a regularization
whose L¹ error is small, then applying the distributional limit to that
fixed smooth kernel. The pole can be anywhere in the ambient space. -/
theorem Represents.potential_limit_all (h : Represents o u w) (hn : 2 ≤ n)
    (hu : Continuous u) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hi : Integrable (mask o w) volume) (hb : ∀ᵐ y, |mask o w y| ≤ B)
    (hv : ∀ t, 0 < t → t ≤ 1/8 → ∀ z ∈ ball o (3/2),
      0 ≤ normalized u t z ∧ normalized u t z ≤ M) (x : X) :
    Tendsto (fun t => newtonPotential o (normalized u t) x) (𝓝[>] (0:ℝ))
      (𝓝 (newtonPotential o w x / (8*((n:ℝ)+1)))) := by
  let D := 8 * ((n:ℝ) + 1)
  have hsmall := (kernel_error_L1 hn x).2.const_mul M
  rw [mul_zero] at hsmall
  have hw := (regular_limit hn hB hi hb x).div_const D
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨j,hj,hj'⟩ := ((hsmall.eventually (gt_mem_nhds he)).and
    (Metric.tendsto_nhds.mp hw _ he)).exists
  have hs := (scale_bounds j).1
  have ht := h.green_limit hu (regular_smooth hn hs) x
  filter_upwards [Metric.tendsto_nhds.mp ht _ he,
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/8)] with t ht' htime
  have hc : Continuous (normalized u t) :=
    ((continuous_green hu htime.1.le).sub hu).div_const _
  have hl := (potential_error hn hs hM hc (hv t htime.1 htime.2.le) x).trans_lt hj
  apply lt_of_le_of_lt (dist_triangle4 _ (conv (regular (scale j)) (mask o (normalized u t)) x)
    (conv (regular (scale j)) (mask o w) x / D) _)
  exact (add_lt_add (add_lt_add hl ht') hj').trans_eq (by ring)

/-- Pointwise convergence on the unit ball for the rectangular increments. -/
theorem Represents.potential_limit (h : Represents o u w) (hn : 2 ≤ n)
    (hu : Continuous u) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hi : Integrable (mask o w) volume) (hb : ∀ᵐ y, |mask o w y| ≤ B)
    (hv : ∀ t, 0 < t → t ≤ 1/8 → ∀ z ∈ ball o (3/2),
      0 ≤ normalized u t z ∧ normalized u t z ≤ M) (x : X) (_hx : x ∈ ball o 1) :
    Tendsto (fun t => newtonPotential o (normalized u t) x) (𝓝[>] (0:ℝ))
      (𝓝 (newtonPotential o w x / (8*((n:ℝ)+1)))) :=
  h.potential_limit_all hn hu hB hM hi hb hv x

end PDEWeak.RoughNewton
