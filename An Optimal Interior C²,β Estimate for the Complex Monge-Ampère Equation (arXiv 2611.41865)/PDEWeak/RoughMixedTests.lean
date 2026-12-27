import PDEWeak.RoughMixedAdd
/-!
# Upper tests for a Bedford–Taylor lower bound

A correction solving the positive part of the density defect turns a
bounded density approximation into a continuous lower bound. The local
comparison argument then only uses this lower bound.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Filter MeasureTheory Metric Set TopologicalSpace InteriorCMA
open scoped ContDiff ComplexOrder ENNReal Topology
open PshLines.FirstPass (ComplexModel complexHessian_dotProduct_mulVec_eq_leviForm)
open PshLines.FirstPass.MongeAmpere
open KEBall.BedfordTaylor
noncomputable section
namespace PDEWeak.RoughMixed

variable {n : ℕ} {Ω : Opens (ComplexModel n)} {u f : ComplexModel n → ℝ}
  {x : ComplexModel n} {r : ℝ}

structure Subsolution (Ω : Opens (ComplexModel n)) (u f : ComplexModel n → ℝ) : Prop where
  psh : IsLocallyBoundedPshOn Ω u
  le : determinantMeasure Ω f ≤ topMeasure psh

theorem corrected {w d h : ComplexModel n → ℝ} (hn : 0 < n)
    (hu : BTSolution Ω u f) (hw : BTSolution Ω w d)
    (hle : ∀ᵐ x ∂volume.restrict (Ω : Set (ComplexModel n)), h x ≤ f x + d x) :
    Subsolution Ω (fun x => u x + w x) h := by
  refine ⟨locallyBoundedPsh_add hu.equation.1 hw.equation.1,
    le_trans ?_ (top_add hn hu.equation.1 hw.equation.1)⟩
  rw [hu.top_eq,hw.top_eq,determinantMeasure,determinantMeasure,determinantMeasure,
    density_add (q := fun z => ENNReal.ofReal ((n.factorial:ℝ)/Real.pi^n * d z))
      (aemeasurable_const.mul hw.measurable).ennreal_ofReal]
  apply withDensity_mono
  filter_upwards [hle,hu.nonnegative,hw.nonnegative] with x hx hfx hdx
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← mul_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hx (by positivity))

/-- Comparison from above on a ball compactly contained in the domain.
The determinant inequality is only required almost everywhere. -/
theorem Subsolution.compare_ball_upper (h : Subsolution Ω u f) (hn : 0 < n)
    (hu : ContinuousOn u Ω) (hsub : closedBall x r ⊆ Ω)
    {ψ : ComplexModel n → ℝ} (hc : ContDiff ℝ ∞ ψ)
    (hpos : ∀ z ∈ ball x r, (complexHessian ψ z).PosSemidef)
    (hdet : ∀ᵐ z ∂volume.restrict (ball x r), (complexHessian ψ z).det.re ≤ f z)
    (hb : ∀ z ∈ sphere x r, u z ≤ ψ z) : ∀ z ∈ ball x r, u z ≤ ψ z := by
  let B : Opens (ComplexModel n) := ⟨ball x r, isOpen_ball⟩
  have hB : B ≤ Ω := ball_subset_closedBall.trans hsub
  have hψ : IsSmoothPshOn B ψ := isSmoothPshOn_of_coordinateHessian hc.contDiffOn hpos
  let huB := IsLocallyBoundedPshOn.mono h.psh hB
  have hμ : topMeasure (isLocallyBoundedPshOn_of_isSmoothPshOn hψ) ≤ topMeasure huB := by
    rw [← topMeasure_restrict h.psh hB, topMeasure_eq_smoothMeasure hψ]
    refine le_trans ?_ (Measure.restrict_mono (Subset.rfl (s := (B : Set (ComplexModel n)))) h.le)
    rw [determinantMeasure,restrict_withDensity B.isOpen.measurableSet,
      Measure.restrict_restrict_of_subset hB]
    apply withDensity_mono
    filter_upwards [hdet] with z hz
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hz (by positivity))
  have hfin : topMeasure huB univ < ⊤ := by
    rw [← topMeasure_restrict h.psh hB, Measure.restrict_apply_univ]
    exact (measure_mono (show (B : Set (ComplexModel n)) ⊆ closedBall x r from
      ball_subset_closedBall)).trans_lt (topMeasure_finite_on_compact h.psh
        (isCompact_closedBall x r) hsub)
  apply le_of_topMeasure_le hn (isLocallyBoundedPshOn_of_isSmoothPshOn hψ) huB
    ((hμ univ).trans_lt hfin) hμ
  · refine ⟨(r + ‖x‖)^2, fun z hz => ?_⟩
    have hzx : ‖z‖ ≤ r + ‖x‖ := by
      simpa using (dist_triangle z x 0).trans (add_le_add
        (mem_ball.mp (show z ∈ ball x r from hz)).le (le_refl (dist x 0)))
    exact pow_le_pow_left₀ (norm_nonneg z) hzx 2
  · intro ε hε
    let W := (Ω : Set (ComplexModel n)) ∩ (fun z => u z - ψ z) ⁻¹' Iio ε
    have ho : IsOpen W := (hu.sub hc.continuous.continuousOn).isOpen_inter_preimage
      Ω.isOpen isOpen_Iio
    refine ⟨closedBall x r \ W, (isCompact_closedBall x r).diff ho, ?_, ?_⟩
    · intro z hz
      apply mem_ball.mpr
      apply lt_of_le_of_ne (mem_closedBall.mp hz.1)
      intro heq
      exact hz.2 ⟨hsub hz.1, (sub_nonpos.mpr (hb z (mem_sphere.mpr heq))).trans_lt hε⟩
    · intro z hz
      have hw : z ∈ W := by
        by_contra hh
        exact hz.2 ⟨ball_subset_closedBall hz.1, hh⟩
      have hl : u z - ψ z < ε := hw.2
      linarith

/-- A positive shift of a semidefinite matrix makes it positive definite
while keeping a strict upper determinant gap on a neighborhood. -/
private theorem upper_nearby {v : ComplexModel n → ℝ} (hv : ContDiff ℝ 2 v)
    (hpos : (complexHessian v x).PosSemidef) (hf : LowerSemicontinuousAt f x)
    (hs : (complexHessian v x).det.re < f x) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ z in 𝓝 x,
      (complexHessian v z + b • (1 : Herm n)).PosDef ∧
      (complexHessian v z + b • (1 : Herm n)).det.re < f z := by
  obtain ⟨a, hda, haf⟩ := exists_between hs
  have hc : Continuous (fun b : ℝ => (complexHessian v x + b • (1 : Herm n)).det.re) :=
    Complex.continuous_re.comp
      (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have he : ∀ᶠ b in 𝓝 (0 : ℝ), (complexHessian v x + b • (1 : Herm n)).det.re < a :=
    (hc.tendsto 0).eventually (gt_mem_nhds (by simpa using hda))
  obtain ⟨b, hba, hb⟩ := ((he.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    self_mem_nhdsWithin).exists
  have hb0 : 0 < b := hb
  let H (z : ComplexModel n) := complexHessian v z + b • (1 : Herm n)
  have hp : (H x).PosDef :=
    Matrix.PosDef.posSemidef_add hpos (Matrix.PosDef.one.smul hb0)
  obtain ⟨V, hV, hxV, hPV⟩ := open_posDef hp
  have hH : ContinuousAt H x := (hessian_continuous_at hv.contDiffAt).add continuousAt_const
  have hd : ContinuousAt (fun z => (H z).det.re) x :=
    Complex.continuous_re.continuousAt.comp (continuous_id.matrix_det.continuousAt.comp hH)
  refine ⟨b, hb0, ?_⟩
  filter_upwards [hH.eventually (hV.eventually_mem hxV),
    hd.eventually (gt_mem_nhds hba), hf a haf] with z hz hzd hzf
  refine ⟨hPV (H z) hz ?_, lt_trans hzd hzf⟩
  exact (complexHessian_isHermitian hv.contDiffAt).add
    (Matrix.isHermitian_one.smul (show IsSelfAdjoint b from rfl))

/-- At an upper contact it suffices to have a positive semidefinite
complex Hessian at the contact point. The test may be only locally C². -/
theorem Subsolution.upper_det (h : Subsolution Ω u f) (hn : 0 < n)
    (hu : ContinuousOn u Ω) (hx : x ∈ Ω) (hf : LowerSemicontinuousAt f x)
    {ψ : ComplexModel n → ℝ} (hψ : ContDiffAt ℝ 2 ψ x)
    (hpos : (complexHessian ψ x).PosSemidef) (he : ψ x = u x)
    (hle : ∀ᶠ z in 𝓝 x, u z ≤ ψ z) :
    f x ≤ (complexHessian ψ x).det.re := by
  by_contra! hs
  obtain ⟨q, hq, hqx, hH, ht⟩ := taylor_lower (ψ := -ψ) hψ.neg
  let v := -q
  have hv : ContDiff ℝ ∞ v := hq.neg
  have hv2 : ContDiff ℝ 2 v := hv.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hvx : v x = u x := by simp [v, hqx, he]
  have hneg {φ : ComplexModel n → ℝ} (hφ : ContDiffAt ℝ 2 φ x) :
      complexHessian (-φ) x = -complexHessian φ x := by
    simpa using complexHessian_smul hφ (-1)
  have hHv : complexHessian v x = complexHessian ψ x := by
    have hq2 : ContDiff ℝ 2 q := hq.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
    rw [show v = -q from rfl, hneg hq2.contDiffAt, hH, hneg hψ, neg_neg]
  rw [← hHv] at hpos hs
  obtain ⟨b, hb, hnear⟩ := upper_nearby hv2 hpos hf hs
  obtain ⟨s, hs0, hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hnear.and (ht (b / 2) (half_pos hb))).and (hle.and (Ω.isOpen.eventually_mem hx)))
  have hbs : 0 < b * s ^ 2 := by positivity
  let c := b * s ^ 2 / 2
  have hsm : ContDiff ℝ ∞ (tilt v x (-b) c) := by
    have hd : ContDiff ℝ ∞ (fun y : ComplexModel n => ‖y - x‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
    unfold tilt
    simp_rw [dist_eq_norm]
    exact (hv.sub (contDiff_const.mul hd)).sub contDiff_const
  have htest (z : ComplexModel n) (hz : z ∈ ball x s) :
      (complexHessian (tilt v x (-b) c) z).PosSemidef ∧
      (complexHessian (tilt v x (-b) c) z).det.re ≤ f z := by
    obtain ⟨hpd, hlt⟩ := (hsub (ball_subset_closedBall hz)).1.1
    rw [(tilt_hessian hv2.contDiffAt x (-b) c).2, neg_smul, sub_neg_eq_add]
    exact ⟨hpd.posSemidef, hlt.le⟩
  have hcomp := h.compare_ball_upper hn hu (fun _ hz => (hsub hz).2.2) hsm
    (fun z hz => (htest z hz).1)
    (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      exact (htest z hz).2)
    (by
      intro z hz
      have hy := hsub (sphere_subset_closedBall hz)
      have hlow := hy.1.2
      have hle' := hy.2.1
      simp only [tilt, v, Pi.neg_apply, mem_sphere.mp hz, c] at hlow ⊢
      linarith)
    x (mem_ball_self hs0)
  simp only [tilt, dist_self, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, hvx, c] at hcomp
  linarith

open Laplacian

theorem Subsolution.viscosity_laplacian {p : ComplexModel n} {g : ComplexModel n → ℝ}
    (h : Subsolution Ω u (fun z => g z ^ n)) (hn : 0 < n) (hu : Continuous u)
    (hg : Continuous g) (hg0 : ∀ z, 0 ≤ g z)
    {M : Herm n} (hm : M.PosDef) (hm1 : M.det = 1) (A : ComplexModel n ≃L[ℝ] ComplexModel n)
    (hA : ∀ (v : ComplexModel n → ℝ) (p y : ComplexModel n), ContDiffAt ℝ 2 v (p + A y) →
      Δ (fun x => v (p + A x)) y = 4 * (M * complexHessian v (p + A y)).trace.re)
    (hx : p + A x ∈ Ω) {ψ : ComplexModel n → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (he : ψ x = u (p + A x)) (hle : ∀ᶠ y in 𝓝 x, u (p + A y) ≤ ψ y) :
    4 * (n:ℝ) * g (p + A x) ≤ Δ ψ x := by
  let F (z : ComplexModel n) := A.symm (z - p)
  let v := ψ ∘ F
  have hF : ContDiff ℝ 2 F := A.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hv : ContDiff ℝ 2 v := hψ.comp hF
  have hleft (y : ComplexModel n) : F (p + A y) = y := by simp [F]
  have hright (z : ComplexModel n) : p + A (F z) = z := by simp [F]
  have hev : v (p + A x) = u (p + A x) := by
    rw [show v = ψ ∘ F from rfl, Function.comp_apply, hleft, he]
  have hlev : ∀ᶠ z in 𝓝 (p + A x), u z ≤ v z := by
    have ht : Tendsto F (𝓝 (p + A x)) (𝓝 x) := by
      simpa only [hleft] using hF.continuous.tendsto (p + A x)
    filter_upwards [ht.eventually hle] with z hz
    rw [hright] at hz
    exact hz
  have hp : (complexHessian v (p + A x)).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (complexHessian_isHermitian hv.contDiffAt)
    intro w
    rw [complexHessian_dotProduct_mulVec_eq_leviForm hv.contDiffAt w]
    exact Complex.nonneg_iff.mpr ⟨upper_levi h.psh.1 hu.continuousOn hx hv hev hlev _,rfl⟩
  have htr := det_to_mixed hn hp (hg0 _) (h.upper_det hn hu.continuousOn hx
    (hg.pow n).continuousAt.lowerSemicontinuousAt hv.contDiffAt hp hev hlev) hm hm1
  have hcomp : (fun y => v (p + A y)) = ψ := funext fun y => congrArg ψ (hleft y)
  have hlap := hA v p x hv.contDiffAt
  rw [hcomp] at hlap
  rw [hlap, mul_assoc]
  exact mul_le_mul_of_nonneg_left htr (by norm_num)

end PDEWeak.RoughMixed
