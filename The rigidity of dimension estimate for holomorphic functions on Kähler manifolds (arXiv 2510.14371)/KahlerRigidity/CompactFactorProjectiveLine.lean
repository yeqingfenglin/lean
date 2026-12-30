import KahlerRigidity.CompactFactor
import KahlerRigidity.ExampleCurvature
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# The sharpness example with projective line factor

The sphere is modeled on the one-point compactification of ℂ with the
two holomorphic charts related by inversion. Its angular metric of
radius one half has coefficient (1 + ‖z‖²)⁻² in both charts. We check
this by taking the limit of the squared distance in each direction,
then use the diagonal Kähler and curvature calculations of
`ExampleCurvature`. The area is defined by integrating the same
coefficient on two complementary hemispheres.

The instances for the projective line are scoped to this namespace.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open Set MeasureTheory Filter Metric OnePoint
open scoped Manifold Topology ENNReal ContDiff
namespace KahlerRigidity.CompactFactor.ProjectiveLine

/-- Reciprocal coordinate on the complex projective line, exchanging zero and infinity. -/
def reciprocal : OnePoint ℂ → OnePoint ℂ :=
  OnePoint.rec (↑(0 : ℂ)) (fun z => if z = 0 then OnePoint.infty else ↑(z⁻¹))

@[simp] theorem reciprocal_infty : reciprocal OnePoint.infty = ↑(0 : ℂ) := rfl

@[simp] theorem reciprocal_zero : reciprocal ↑(0 : ℂ) = OnePoint.infty := by
  change (if (0 : ℂ) = 0 then _ else _) = _
  exact if_pos rfl

theorem reciprocal_coe {z : ℂ} (hz : z ≠ 0) : reciprocal ↑z = ↑(z⁻¹) := by
  change (if z = 0 then _ else _) = _
  exact if_neg hz

@[simp] theorem reciprocal_involutive (z : OnePoint ℂ) : reciprocal (reciprocal z) = z := by
  induction z with
  | infty => simp
  | coe z =>
    by_cases hz : z = 0
    · simp [hz]
    rw [reciprocal_coe hz, reciprocal_coe (inv_ne_zero hz), inv_inv]

theorem reciprocal_continuous : Continuous reciprocal := by
  have hF : coclosedCompact ℂ = Bornology.cobounded ℂ := by
    rw [coclosedCompact_eq_cocompact, cobounded_eq_cocompact]
  rw [OnePoint.continuous_iff, reciprocal_infty]
  constructor
  · refine ((OnePoint.continuous_coe.tendsto 0).comp
      (show Tendsto Inv.inv (coclosedCompact ℂ) (𝓝 0) from
        hF.symm ▸ tendsto_inv₀_cobounded)).congr' ?_
    rw [coclosedCompact_eq_cocompact]
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
    exact (reciprocal_coe hz).symm
  · refine continuous_iff_continuousAt.mpr fun z => ?_
    by_cases hz : z = 0
    · subst z
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt, reciprocal_zero]
      refine (OnePoint.tendsto_coe_infty.comp (show Tendsto Inv.inv (𝓝[≠] (0 : ℂ))
        (coclosedCompact ℂ) from hF.symm ▸ tendsto_inv₀_nhdsNE_zero)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (reciprocal_coe hz).symm
    refine (OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)).congr ?_
    filter_upwards [eventually_ne_nhds hz] with w hw
    exact (reciprocal_coe hw).symm

def inversion : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun := reciprocal
  invFun := reciprocal
  left_inv := reciprocal_involutive
  right_inv := reciprocal_involutive
  continuous_toFun := reciprocal_continuous
  continuous_invFun := reciprocal_continuous

/-- The affine chart omitting infinity. -/
def affine : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  (OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph ((↑) : ℂ → OnePoint ℂ)).symm

/-- The chart at infinity omits zero. -/
def polar : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  inversion.toOpenPartialHomeomorph.trans affine

@[simp] theorem affine_symm (z : ℂ) : affine.symm z = ↑z := rfl

@[simp] theorem polar_symm (z : ℂ) : polar.symm z = reciprocal ↑z := rfl

@[simp] theorem mem_affine (z : ℂ) : (↑z : OnePoint ℂ) ∈ affine.source := ⟨z, mem_univ _, rfl⟩

@[simp] theorem infty_not_mem_affine : OnePoint.infty ∉ affine.source := by
  rintro ⟨z,h⟩
  exact OnePoint.coe_ne_infty z h.2

@[simp] theorem affine_coe (z : ℂ) : affine ↑z = z :=
  affine.right_inv (show z ∈ affine.target from mem_univ _)

@[simp] theorem infty_mem_polar : OnePoint.infty ∈ polar.source :=
  ⟨mem_univ _, mem_affine 0⟩

theorem zero_not_mem_polar : (↑(0 : ℂ) : OnePoint ℂ) ∉ polar.source := by
  intro h
  have hn : reciprocal ↑(0 : ℂ) ∈ affine.source := h.2
  exact infty_not_mem_affine (reciprocal_zero ▸ hn)

/-- The two affine charts of the complex projective line. -/
scoped instance charts : ChartedSpace ℂ (OnePoint ℂ) where
  atlas := {affine, polar}
  chartAt := OnePoint.rec polar (fun _ => affine)
  mem_chart_source z := by
    induction z with
    | infty => exact infty_mem_polar
    | coe z => exact mem_affine z
  chart_mem_atlas z := by
    induction z with
    | infty => exact Or.inr rfl
    | coe z => exact Or.inl rfl

open OpenPartialHomeomorph

theorem transition {e e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (he : e ∈ atlas ℂ (OnePoint ℂ)) (he' : e' ∈ atlas ℂ (OnePoint ℂ)) :
    EqOn (e.symm ≫ₕ e') id (e.symm ≫ₕ e').source ∨
    ((e.symm ≫ₕ e').source ⊆ {0}ᶜ ∧ EqOn (e.symm ≫ₕ e') Inv.inv (e.symm ≫ₕ e').source) := by
  change e = affine ∨ e = polar at he
  change e' = affine ∨ e' = polar at he'
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact Or.inl fun z hz => affine.right_inv hz.1
  · have h : (affine.symm ≫ₕ polar).source ⊆ {0}ᶜ := by
      rintro z hz (rfl : z = 0)
      exact zero_not_mem_polar hz.2
    refine Or.inr ⟨h, fun z hz => ?_⟩
    change affine (reciprocal ↑z) = z⁻¹
    rw [reciprocal_coe (h hz), affine_coe]
  · have h : (polar.symm ≫ₕ affine).source ⊆ {0}ᶜ := by
      rintro z hz (rfl : z = 0)
      have hn : reciprocal ↑(0 : ℂ) ∈ affine.source := hz.2
      exact infty_not_mem_affine (reciprocal_zero ▸ hn)
    refine Or.inr ⟨h, fun z hz => ?_⟩
    change affine (reciprocal ↑z) = z⁻¹
    rw [reciprocal_coe (h hz), affine_coe]
  · exact Or.inl fun z hz => polar.right_inv hz.1

scoped instance complexManifold (n : ℕ∞ω) : IsManifold 𝓘(ℂ, ℂ) n (OnePoint ℂ) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  apply ContDiffOn.mono (s := (e.symm ≫ₕ e').source) _ (fun _ h => h.1)
  rcases transition he he' with h | ⟨h, heq⟩
  · exact contDiffOn_id.congr h
  · exact (contDiffOn_id.inv (fun _ hz => h hz)).congr heq

section FubiniStudy

open InnerProductGeometry

/-- A positive multiple of the inverse stereographic parameterization of the unit sphere. -/
def direction : OnePoint ℂ → EuclideanSpace ℝ (Fin 3) :=
  OnePoint.rec !₂[0, 0, -1] (fun z => !₂[2*z.re, 2*z.im, 1-‖z‖^2])

theorem norm_direction (z : ℂ) : ‖direction ↑z‖ = 1 + ‖z‖^2 := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ i, ‖(![2*z.re, 2*z.im, 1-‖z‖^2] i : ℝ)‖^2) = _
  simp [Fin.sum_univ_succ, Real.norm_eq_abs, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem norm_direction_infty : ‖direction OnePoint.infty‖ = 1 := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ i, ‖(![0, 0, -1] i : ℝ)‖^2) = _
  simp [Fin.sum_univ_succ]

theorem direction_ne_zero (z : OnePoint ℂ) : direction z ≠ 0 := by
  rw [← norm_pos_iff]
  induction z with
  | coe z => rw [norm_direction]; positivity
  | infty => rw [norm_direction_infty]; exact one_pos

/-- The round distance on the sphere of radius one half. -/
def fsDist (x y : OnePoint ℂ) : ℝ := angle (direction x) (direction y) / 2

@[simp] theorem fsDist_self (x : OnePoint ℂ) : fsDist x x = 0 := by
  rw [fsDist, angle_self (direction_ne_zero x), zero_div]

theorem fsDist_comm (x y : OnePoint ℂ) : fsDist x y = fsDist y x := by
  rw [fsDist, fsDist, angle_comm]

theorem fsDist_triangle (x y z : OnePoint ℂ) : fsDist x z ≤ fsDist x y + fsDist y z := by
  unfold fsDist
  rw [← add_div]
  exact div_le_div_of_nonneg_right (angle_le_angle_add_angle ..) (by norm_num)

theorem fsDist_nonneg (x y : OnePoint ℂ) : 0 ≤ fsDist x y :=
  div_nonneg (angle_nonneg ..) (by norm_num)

theorem cos_dist (x y : OnePoint ℂ) :
    Real.cos (2 * fsDist x y) = inner ℝ (direction x) (direction y) /
      (‖direction x‖ * ‖direction y‖) := by
  rw [fsDist, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), cos_angle]

theorem cos_finite (z w : ℂ) : Real.cos (2 * fsDist ↑z ↑w) =
    1 - 2 * ‖z-w‖^2 / ((1 + ‖z‖^2) * (1 + ‖w‖^2)) := by
  rw [cos_dist, norm_direction, norm_direction, PiLp.inner_apply]
  change (∑ i, inner ℝ (![2*z.re, 2*z.im, 1-‖z‖^2] i : ℝ)
    (![2*w.re, 2*w.im, 1-‖w‖^2] i : ℝ)) / _ = _
  field_simp
  simp [Fin.sum_univ_succ, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem cos_infty (z : ℂ) : Real.cos (2 * fsDist OnePoint.infty ↑z) =
    1 - 2 / (1 + ‖z‖^2) := by
  rw [cos_dist, norm_direction_infty, norm_direction, PiLp.inner_apply]
  change (∑ i, inner ℝ (![0, 0, -1] i : ℝ)
    (![2*z.re, 2*z.im, 1-‖z‖^2] i : ℝ)) / _ = _
  field_simp
  simp [Fin.sum_univ_succ]
  ring

theorem cos_polar (z w : ℂ) : Real.cos (2 * fsDist (polar.symm z) (polar.symm w)) =
    1 - 2 * ‖z-w‖^2 / ((1 + ‖z‖^2) * (1 + ‖w‖^2)) := by
  simp only [polar_symm]
  by_cases hz : z = 0
  · subst z
    by_cases hw : w = 0
    · simp [hw]
    rw [reciprocal_zero, reciprocal_coe hw, cos_infty, norm_inv]
    simp only [zero_sub, norm_neg, norm_zero]
    have hn := norm_pos_iff.mpr hw
    field_simp
    ring
  rw [reciprocal_coe hz]
  by_cases hw : w = 0
  · subst w
    rw [reciprocal_zero, fsDist_comm, cos_infty, norm_inv]
    simp only [sub_zero, norm_zero]
    have hn := norm_pos_iff.mpr hz
    field_simp
    ring
  rw [reciprocal_coe hw, cos_finite, inv_sub_inv hz hw, norm_div, norm_mul,
    norm_sub_rev w z, norm_inv, norm_inv]
  have hnz := norm_pos_iff.mpr hz
  have hnw := norm_pos_iff.mpr hw
  field_simp
  ring

theorem dist_eq_half_arccos (x y : OnePoint ℂ) :
    fsDist x y = Real.arccos (Real.cos (2 * fsDist x y)) / 2 := by
  rw [fsDist, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.arccos_cos (angle_nonneg ..) (angle_le_pi ..)]

theorem ne_infty_dist (z : ℂ) : fsDist OnePoint.infty ↑z ≠ 0 := by
  intro h
  have he := cos_infty z
  rw [h, mul_zero, Real.cos_zero] at he
  linarith [show 0 < (2:ℝ)/(1 + ‖z‖^2) by positivity]

theorem fsDist_separates (x y : OnePoint ℂ) (h : fsDist x y = 0) : x = y := by
  induction x with
  | infty =>
    induction y with
    | infty => rfl
    | coe w => exact (ne_infty_dist w h).elim
  | coe z =>
    induction y with
    | infty => exact (ne_infty_dist z ((fsDist_comm ..).trans h)).elim
    | coe w =>
      by_contra! hne
      have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (show z ≠ w from fun e => hne (congrArg _ e)))
      have he := cos_finite z w
      rw [h, mul_zero, Real.cos_zero] at he
      linarith [show 0 < 2 * ‖z-w‖^2 / ((1 + ‖z‖^2) * (1 + ‖w‖^2)) by positivity]

theorem dist_chart_continuous {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (he : e ∈ atlas ℂ (OnePoint ℂ)) (z : ℂ) :
    Continuous (fun w => fsDist (e.symm z) (e.symm w)) := by
  have h (w : ℂ) : fsDist (e.symm z) (e.symm w) =
      Real.arccos (1 - 2 * ‖z-w‖^2 / ((1 + ‖z‖^2) * (1 + ‖w‖^2))) / 2 := by
    rw [dist_eq_half_arccos]
    change e = affine ∨ e = polar at he
    rcases he with rfl | rfl
    · rw [affine_symm, affine_symm, cos_finite]
    · rw [cos_polar]
  simp_rw [h]
  fun_prop (disch := intro; positivity)

theorem dist_tendsto_self (x : OnePoint ℂ) : Tendsto (fsDist x) (𝓝 x) (𝓝 0) := by
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have h := (dist_chart_continuous (chart_mem_atlas ℂ x) (e x)).continuousAt.comp
    (e.continuousAt hx)
  have he : (fun w => fsDist (e.symm (e x)) (e.symm w)) ∘ e =ᶠ[𝓝 x] fsDist x := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    simp only [Function.comp_apply, e.left_inv hx, e.left_inv hy]
  simpa using (h.congr he).tendsto

theorem dist_continuous (x : OnePoint ℂ) : Continuous (fsDist x) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have hl := (tendsto_const_nhds (x := fsDist x y)).sub (dist_tendsto_self y)
  have hu := (tendsto_const_nhds (x := fsDist x y)).add (dist_tendsto_self y)
  rw [sub_zero] at hl
  rw [add_zero] at hu
  exact hl.squeeze hu (fun z => sub_le_iff_le_add.mpr (by
    rw [fsDist_comm y z]; exact fsDist_triangle x z y)) (fsDist_triangle x y)

scoped instance metric : MetricSpace (OnePoint ℂ) :=
  MetricSpace.ofDistTopology fsDist fsDist_self fsDist_comm fsDist_triangle (by
    intro s
    constructor
    · intro hs x hx
      rcases sᶜ.eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, fun y _ => by
          by_contra hn
          have hcs : y ∈ sᶜ := hn
          rw [h] at hcs
          exact hcs⟩
      obtain ⟨z,hz,hm⟩ := hs.isClosed_compl.isCompact.exists_isMinOn h
        (dist_continuous x).continuousOn
      have hpos : 0 < fsDist x z := lt_of_le_of_ne (fsDist_nonneg ..) (fun he =>
        hz ((fsDist_separates _ _ he.symm) ▸ hx))
      refine ⟨_, hpos, fun y hy => ?_⟩
      by_contra hn
      exact hy.not_ge (hm hn)
    · intro h
      refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
      obtain ⟨ε,hε,he⟩ := h x hx
      exact Filter.mem_of_superset ((dist_tendsto_self x).eventually (gt_mem_nhds hε))
        (fun y hy => he y hy)) fsDist_separates

open ExampleMetric

theorem coefficient_eq (z : ℂ) :
    coefficient (-1) z.re z.im = ((1 + ‖z‖^2)^2)⁻¹ := by
  rw [← density_sq]
  unfold density
  rw [show ((-1:ℝ) - 1)/2 = -1 by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_one, inv_pow]

theorem reciprocal_isometry {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    coefficient (-1) (z⁻¹).re (z⁻¹).im * ‖deriv (fun t : ℂ => t⁻¹) z * v‖^2 =
      coefficient (-1) z.re z.im * ‖v‖^2 := by
  rw [(hasDerivAt_inv hz).deriv, coefficient_eq, coefficient_eq, norm_mul, norm_neg,
    norm_inv, norm_inv, norm_pow]
  have hn := norm_pos_iff.mpr hz
  field_simp
  ring

theorem sin_sq_chart {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (he : e ∈ atlas ℂ (OnePoint ℂ)) (z w : ℂ) :
    Real.sin (dist (e.symm z) (e.symm w)) ^ 2 =
      ‖z-w‖^2 / ((1 + ‖z‖^2) * (1 + ‖w‖^2)) := by
  have h : Real.cos (2 * dist (e.symm z) (e.symm w)) =
      1 - 2 * ‖z-w‖^2 / ((1 + ‖z‖^2) * (1 + ‖w‖^2)) := by
    change e = affine ∨ e = polar at he
    rcases he with rfl | rfl
    · exact cos_finite z w
    · exact cos_polar z w
  rw [Real.cos_two_mul', mul_div_assoc] at h
  linarith [Real.sin_sq_add_cos_sq (dist (e.symm z) (e.symm w))]

/-- The angular metric recovers the Fubini–Study coefficient infinitesimally
in either chart, including at the point at infinity. -/
theorem metric_derivative_sq {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (he : e ∈ atlas ℂ (OnePoint ℂ)) (z v : ℂ) :
    Tendsto (fun t : ℝ => dist (e.symm z) (e.symm (z + t • v)) ^ 2 / t^2)
      (𝓝[≠] 0) (𝓝 (coefficient (-1) z.re z.im * ‖v‖^2)) := by
  let D (t : ℝ) := dist (e.symm z) (e.symm (z + t • v))
  have hD : Tendsto D (𝓝[≠] 0) (𝓝 0) := by
    have h : Continuous D := (dist_chart_continuous he z).comp
      (show Continuous (fun t : ℝ => z + t • v) by fun_prop)
    simpa [D] using (h.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have hs : Tendsto (fun t => Real.sinc (D t)) (𝓝[≠] 0) (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_sinc.continuousAt.tendsto.comp hD
  have hw : Tendsto (fun t : ℝ => ‖z + t • v‖) (𝓝[≠] 0) (𝓝 ‖z‖) := by
    simpa using ((show Continuous (fun t : ℝ => ‖z + t • v‖) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have hr := ((tendsto_const_nhds (x := ‖v‖^2)).div
    ((tendsto_const_nhds (x := 1 + ‖z‖^2)).mul
      ((tendsto_const_nhds (x := (1:ℝ))).add (hw.pow 2))) (by positivity)).div
      (hs.pow 2) (by norm_num)
  rw [one_pow, div_one, ← sq, div_eq_inv_mul (‖v‖^2), ← coefficient_eq] at hr
  refine hr.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hs.eventually (lt_mem_nhds zero_lt_one)] with t ht hs'
  have ht' : t ≠ 0 := ht
  have hn : Real.sinc (D t) ≠ 0 := ne_of_gt hs'
  have h := sin_sq_chart he z (z + t • v)
  have heq : Real.sin (D t) = Real.sinc (D t) * D t := by
    by_cases hd : D t = 0
    · simp [hd]
    rw [Real.sinc_of_ne_zero hd, div_mul_cancel₀ _ hd]
  change Real.sin (D t) ^ 2 = _ at h
  rw [heq, mul_pow, sub_add_cancel_left, norm_neg, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs] at h
  change ‖v‖^2 / ((1 + ‖z‖^2) * (1 + ‖z + t • v‖^2)) / Real.sinc (D t)^2 =
    D t ^ 2 / t^2
  field_simp at h ⊢
  linarith

end FubiniStudy

section Area

open ExampleMetric

scoped instance measurableSpace : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)

scoped instance borelSpace : BorelSpace (OnePoint ℂ) := ⟨rfl⟩

/-- The conformal area form in a coordinate domain. -/
def chartArea (s : Set ℂ) :=
  (volume.restrict s).withDensity (fun z => ENNReal.ofReal (coefficient (-1) z.re z.im))

theorem chartArea_finite {s : Set ℂ} (hs : s ⊆ closedBall (0:ℂ) 1) :
    IsFiniteMeasure (chartArea s) := by
  apply isFiniteMeasure_withDensity
  apply ne_of_lt
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ => 1) fun z => ?_) ?_
  · rw [coefficient_eq]
    refine ENNReal.ofReal_le_one.mpr ?_
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by simp))
  · simp only [lintegral_const, one_mul, Measure.restrict_apply_univ]
    exact (measure_mono hs).trans_lt measure_closedBall_lt_top

/-- Split into a closed hemisphere in the affine chart and the complementary
open hemisphere in the chart at infinity. The equator is counted once. -/
def area : Measure (OnePoint ℂ) :=
  (chartArea (closedBall 0 1)).map affine.symm + (chartArea (ball 0 1)).map polar.symm

instance finite_area : IsFiniteMeasure area := by
  have hc := chartArea_finite (s := closedBall 0 1) (Subset.refl _)
  have hb := chartArea_finite (s := ball 0 1) ball_subset_closedBall
  unfold area
  infer_instance

theorem hemisphere_partition :
    polar.symm '' ball (0:ℂ) 1 = (affine.symm '' closedBall (0:ℂ) 1)ᶜ := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
    rw [affine_symm, polar_symm] at he
    by_cases hn : z = 0
    · rw [hn, reciprocal_zero] at he
      exact OnePoint.coe_ne_infty w he
    rw [reciprocal_coe hn, OnePoint.coe_eq_coe] at he
    subst w
    rw [mem_ball, dist_zero_right] at hz
    rw [mem_closedBall, dist_zero_right, norm_inv] at hw
    exact (one_lt_inv₀ (norm_pos_iff.mpr hn) |>.mpr hz).not_ge hw
  · intro hx
    induction x with
    | infty => exact ⟨0, mem_ball_self one_pos, by simp⟩
    | coe z =>
      have hz : 1 < ‖z‖ := lt_of_not_ge fun h =>
        hx ⟨z, by rwa [mem_closedBall, dist_zero_right], rfl⟩
      have hn : z ≠ 0 := norm_pos_iff.mp (one_pos.trans hz)
      exact ⟨z⁻¹, by rw [mem_ball, dist_zero_right, norm_inv]; exact inv_lt_one_of_one_lt₀ hz,
        by rw [polar_symm, reciprocal_coe (inv_ne_zero hn), inv_inv]⟩

theorem area_pos : 0 < area univ := by
  rw [area, Measure.add_apply]
  refine lt_of_lt_of_le ?_ le_self_add
  have hmeas : Measurable affine.symm := OnePoint.continuous_coe.measurable
  rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ,
    chartArea, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hcont : Continuous (fun z : ℂ => coefficient (-1) z.re z.im) := by
    simp_rw [coefficient_eq]
    fun_prop (disch := intro; positivity)
  rw [lintegral_pos_iff_support hcont.measurable.ennreal_ofReal]
  have hsup : Function.support (fun z : ℂ =>
      ENNReal.ofReal (coefficient (-1) z.re z.im)) = univ :=
    eq_univ_of_forall fun z => (ENNReal.ofReal_pos.mpr (coefficient_pos ..)).ne'
  rw [hsup, Measure.restrict_apply_univ]
  exact measure_closedBall_pos _ _ one_pos

end Area

section Product

open ExampleMetric

attribute [-instance] Prod.pseudoMetricSpaceMax Prod.metricSpaceMax

/-- The metric tangent form of the product is precisely the diagonal
Hermitian form used for the Kähler and curvature calculations. -/
theorem product_metric_derivative_sq {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (he : e ∈ atlas ℂ (OnePoint ℂ)) {m : ℕ} (x u : Base m) (z v : ℂ) :
    letI := productMetric (Base m) (OnePoint ℂ)
    Tendsto (fun t : ℝ => dist (x, e.symm z) (x + t • u, e.symm (z + t • v)) ^ 2 / t^2)
      (𝓝[≠] 0) (𝓝 (productNormSq (productCoefficients (-1))
        (fun i : Option (Fin m) => i.elim z (fun j => x j))
        (fun i => i.elim v (fun j => u j)))) := by
  let _ := productMetric (Base m) (OnePoint ℂ)
  have hu : Tendsto (fun t : ℝ => dist x (x + t • u) ^ 2 / t^2)
      (𝓝[≠] 0) (𝓝 (‖u‖^2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : t ≠ 0 := ht
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    field_simp
  have h := hu.add (metric_derivative_sq he z v)
  have hval : productNormSq (productCoefficients (-1))
      (fun i : Option (Fin m) => i.elim z (fun j => x j))
      (fun i => i.elim v (fun j => u j)) =
      ‖u‖^2 + coefficient (-1) z.re z.im * ‖v‖^2 := by
    rw [productNormSq, Fintype.sum_option, EuclideanSpace.norm_sq_eq, add_comm]
    simp [productCoefficients, coefficient]
  rw [hval]
  refine h.congr fun t => ?_
  simp only [productMetric_dist, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
    add_div]

/-- The metric tangent form just identified has symmetric holomorphic
coordinate derivatives and nonnegative bisectional curvature. -/
theorem product_kahler_curvature {m : ℕ} (z : Option (Fin m) → ℂ) :
    (∀ i j k : Option (Fin m), ∀ v : ℂ,
      deriv (fun t : ℝ => productEntry (productCoefficients (-1))
        (fun l => if l = k then z l + t*v else z l) i j) 0 =
      deriv (fun t : ℝ => productEntry (productCoefficients (-1))
        (fun l => if l = i then z l + t*v else z l) k j) 0) ∧
    (∀ v w : Option (Fin m) → ℂ,
      0 ≤ productBisectional (productCoefficients (-1)) z v w) :=
  ⟨product_kahler _ z, productBisectional_nonneg (by norm_num) z⟩

/-- The sharpness example in complex dimension m + 1. It is complete,
attains N₃ in every degree, admits no injective holomorphic
map to affine space, and has submaximal volume growth. -/
theorem sharpness (m : ℕ) :
    letI := productMetric (Base m) (OnePoint ℂ)
    CompleteSpace (Base m × OnePoint ℂ) ∧
    (∀ d : ℕ, Module.finrank ℂ (growthSpace
      (holAlgebra (𝓘(ℂ, Base m).prod 𝓘(ℂ, ℂ)) (Base m × OnePoint ℂ))
        (0, OnePoint.infty) d) = N₃ (m+1) d) ∧
    (∀ f : Base m × OnePoint ℂ → (Fin (m+1) → ℂ),
      MDifferentiable (𝓘(ℂ, Base m).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, Fin (m+1) → ℂ) f →
      ¬ Function.Injective f) ∧
    ¬ MaximalVolumeGrowth ((volume : Measure (Base m)).prod area) (m+1) := by
  let _ := productMetric (Base m) (OnePoint ℂ)
  exact ⟨inferInstance, fun d => product_dimension m d _,
    fun _ hf => compact_factor_no_embedding (0 : Base m) hf,
    not_maximal_volume_growth m area⟩

end Product

section Coordinates

abbrev coordinates (m : ℕ) : (Base m × ℂ) ≃L[ℂ] (Fin (m+1) → ℂ) :=
  (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by
    simp [Base, Module.finrank_prod])).some

abbrev productModel (m : ℕ) := 𝓘(ℂ, Base m).prod 𝓘(ℂ, ℂ)

/-- Express the product atlas in the coordinate space of the main results. -/
abbrev coordinateAtlas (m : ℕ) : ChartedSpace (Fin (m+1) → ℂ) (Base m × OnePoint ℂ) where
  atlas := (fun e => e.trans (coordinates m).toHomeomorph.toOpenPartialHomeomorph) ''
    atlas (ModelProd (Base m) ℂ) (Base m × OnePoint ℂ)
  chartAt x := (chartAt (ModelProd (Base m) ℂ) x).trans
    (coordinates m).toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source x := ⟨mem_chart_source _ x, mem_univ _⟩
  chart_mem_atlas x := ⟨_, chart_mem_atlas _ x, rfl⟩

theorem coordinateManifold (m : ℕ) (n : ℕ∞ω) :
    letI := coordinateAtlas m
    IsManifold 𝓘(ℂ, Fin (m+1) → ℂ) n (Base m × OnePoint ℂ) := by
  let _ := coordinateAtlas m
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  have hf := ((contDiffGroupoid n (productModel m)).compatible ha hb).1
  refine (coordinates m).contDiff.comp_contDiffOn
    (hf.comp (coordinates m).symm.contDiff.contDiffOn ?_)
  intro y hy
  exact ⟨⟨hy.1.1.2, hy.1.2.1⟩, ⟨_, rfl⟩⟩

theorem differentiable_rechart (m : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : Base m × OnePoint ℂ → F) :
    letI := coordinateAtlas m
    MDifferentiable 𝓘(ℂ, Fin (m+1) → ℂ) 𝓘(ℂ, F) f ↔
      MDifferentiable (productModel m) 𝓘(ℂ, F) f := by
  let _ := coordinateAtlas m
  refine forall_congr' fun x => ?_
  rw [mdifferentiableAt_iff, mdifferentiableAt_iff,
    ModelWithCorners.Boundaryless.range_eq_univ, ModelWithCorners.Boundaryless.range_eq_univ,
    differentiableWithinAt_univ, differentiableWithinAt_univ]
  apply and_congr_right
  intro _
  let g := writtenInExtChartAt (productModel m) 𝓘(ℂ, F) x f
  let y := extChartAt (productModel m) x x
  let e := coordinates m
  change DifferentiableAt ℂ (g ∘ e.symm) (e y) ↔ DifferentiableAt ℂ g y
  constructor
  · intro h
    simpa [Function.comp_def] using h.comp y e.differentiableAt
  · intro h
    exact (show DifferentiableAt ℂ g (e.symm (e y)) by simpa).comp _ e.symm.differentiableAt

attribute [-instance] Prod.pseudoMetricSpaceMax Prod.metricSpaceMax

/-- The same counterexample in the precise model and notation of
`BiholomorphicToSpace` and the Euclidean dimension threshold. -/
theorem coordinate_sharpness (m : ℕ) :
    letI := coordinateAtlas m
    letI := productMetric (Base m) (OnePoint ℂ)
    IsManifold 𝓘(ℂ, Fin (m+1) → ℂ) ω (Base m × OnePoint ℂ) ∧
    ConnectedSpace (Base m × OnePoint ℂ) ∧
    CompleteSpace (Base m × OnePoint ℂ) ∧
    (0 < m → NoncompactSpace (Base m × OnePoint ℂ)) ∧
    (∀ d : ℕ, Module.finrank ℂ (O (m+1)
      ((0, OnePoint.infty) : Base m × OnePoint ℂ) d) = N₃ (m+1) d) ∧
    ¬ BiholomorphicToSpace (m+1) (Base m × OnePoint ℂ) ∧
    ¬ MaximalVolumeGrowth ((volume : Measure (Base m)).prod area) (m+1) := by
  let _ := coordinateAtlas m
  let _ := productMetric (Base m) (OnePoint ℂ)
  obtain ⟨hc, hd, hne, hv⟩ := sharpness m
  refine ⟨coordinateManifold m ω, inferInstance, hc, ?_, ?_, ?_, hv⟩
  · intro hm
    let _ : NeZero m := ⟨hm.ne'⟩
    infer_instance
  · have he : holAlgebra 𝓘(ℂ, Fin (m+1) → ℂ) (Base m × OnePoint ℂ) =
        holAlgebra (productModel m) (Base m × OnePoint ℂ) := by
      ext f
      exact differentiable_rechart m f
    unfold O holomorphicAlgebra
    rw [he]
    exact hd
  · rintro ⟨e, he, _⟩
    exact hne e ((differentiable_rechart m e).mp he) e.injective

end Coordinates

end KahlerRigidity.CompactFactor.ProjectiveLine
