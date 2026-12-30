import KahlerRigidity.AtlasInversePiola

/-!
# Cauchy–Riemann identities for a signed convolution

The chart and function are smooth in the same real coordinates.
Their differentials are simultaneously complex linear with respect
to the complex structure in those coordinates. We impose no smoothness
on the inverse chart and no rank condition.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff

namespace KahlerRigidity.AtlasInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {e : OpenPartialHomeomorph E E} {G : E → ℂ} {ρ : E → ℝ} {m : ℕ}

/-- The common source complex structure is used only to witness
simultaneous multiplication by the imaginary unit. -/
structure RealPair (e : OpenPartialHomeomorph E E) (G : E → ℂ) : Prop where
  chart : ∀ x ∈ e.source, ContDiffAt ℝ ∞ e x
  smooth : ∀ x ∈ e.source, ContDiffAt ℝ ∞ G x
  intertwine : ∀ x ∈ e.source, ∀ u, ∃ w,
    fderiv ℝ e x w = Complex.I • fderiv ℝ e x u ∧
    fderiv ℝ G x w = Complex.I * fderiv ℝ G x u

def jac (e : OpenPartialHomeomorph E E) (x : E) : ℝ :=
  (fderiv ℝ e x).det

def test (e : OpenPartialHomeomorph E E) (G : E → ℂ) (ρ : E → ℝ) (z x : E) : ℂ :=
  ρ (z - e x) • G x

def weight (e : OpenPartialHomeomorph E E) (ρ : E → ℝ) (z x : E) : ℝ :=
  ρ (z - e x) * jac e x

def kernelD (e : OpenPartialHomeomorph E E) (G : E → ℂ) (ρ : E → ℝ) (z x : E) :
    E →L[ℝ] ℂ :=
  (fderiv ℝ ρ (z - e x)).smulRight (jac e x • G x)

variable (b : Module.Basis (Fin (m+1)) ℝ E)

def flux (b : Module.Basis (Fin (m+1)) ℝ E) (e : OpenPartialHomeomorph E E)
    (G : E → ℂ) (ρ : E → ℝ) (z v x : E) : ℂ :=
  fderiv ℝ (test e G ρ z) x (adjugate b e x v)

namespace RealPair

theorem one (h : RealPair e G) : RealPair e (fun _ => 1) := by
  refine ⟨h.chart, fun _ _ => contDiffAt_const, ?_⟩
  intro x hx u
  obtain ⟨w, hw, _⟩ := h.intertwine x hx u
  exact ⟨w, hw, by simp⟩

theorem continuousAt_jac (h : RealPair e G) {x : E} (hx : x ∈ e.source) :
    ContinuousAt (jac e) x :=
  ContinuousLinearMap.continuous_det.continuousAt.comp
    (((h.chart x hx).fderiv_right (m:=∞) (by simp)).continuousAt)

theorem smooth_test (h : RealPair e G) (hρ : ContDiff ℝ ∞ ρ) (z : E) {x : E}
    (hx : x ∈ e.source) : ContDiffAt ℝ ∞ (test e G ρ z) x :=
  (hρ.contDiffAt.comp x (contDiffAt_const.sub (h.chart x hx))).smul (h.smooth x hx)

theorem continuousAt_weight (h : RealPair e G) (hρ : ContDiff ℝ ∞ ρ) (z : E) {x : E}
    (hx : x ∈ e.source) : ContinuousAt (weight e ρ z) x :=
  (hρ.continuous.continuousAt.comp (continuousAt_const.sub (e.continuousAt hx))).mul
    (h.continuousAt_jac hx)

theorem continuousAt_kernelD (h : RealPair e G) (hρ : ContDiff ℝ ∞ ρ) (p : E × E)
    (hx : p.2 ∈ e.source) :
    ContinuousAt (fun q : E × E => kernelD e G ρ q.1 q.2) p := by
  exact ((ContinuousLinearMap.smulRightL ℝ E ℂ).continuous.continuousAt.comp
    ((hρ.continuous_fderiv (by simp)).continuousAt.comp
      (continuousAt_fst.sub ((e.continuousAt hx).comp continuousAt_snd)))).clm_apply
        (((h.continuousAt_jac hx).smul (h.smooth _ hx).continuousAt).comp continuousAt_snd)

theorem continuousAt_flux (h : RealPair e G) (hρ : ContDiff ℝ ∞ ρ) (z v : E) {x : E}
    (hx : x ∈ e.source) : ContinuousAt (flux b e G ρ z v) x :=
  (((h.smooth_test hρ z hx).fderiv_right (m:=∞) (by simp)).continuousAt).clm_apply
    (by
      unfold ContinuousAt adjugate
      apply tendsto_finsetSum
      intro i _
      exact ((smooth_cofactor b (h.chart x hx) v i).continuousAt.smul continuousAt_const).tendsto)

/-- Cancellation of the derivative of the translated kernel.
This identity works even at a critical point for vectors in the range. -/
theorem flux_apply (h : RealPair e G) (hρ : ContDiff ℝ ∞ ρ) (z u : E) {x : E}
    (hx : x ∈ e.source) :
    flux b e G ρ z (fderiv ℝ e x u) x + kernelD e G ρ z x (fderiv ℝ e x u) =
    weight e ρ z x • fderiv ℝ G x u := by
  have hD := (hρ.differentiable (by simp) (z - e x)).hasFDerivAt.comp x
    (((h.chart x hx).differentiableAt (by simp)).hasFDerivAt.const_sub z)
  unfold flux kernelD weight jac
  rw [show test e G ρ z = (ρ ∘ fun x => z - e x) • G from rfl]
  rw [adjugate_apply, map_smul, fderiv_smul hD.differentiableAt
    ((h.smooth x hx).differentiableAt (by simp)), hD.fderiv]
  simp [Complex.real_smul, Function.comp]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- An open chart has dense regular points by the equal-dimensional
measure-zero form of Sard's theorem. -/
theorem regular_frequently (h : RealPair e G) {x : E} (hx : x ∈ e.source) :
    ∃ᶠ y in 𝓝 x, y ∈ e.source ∧ jac e y ≠ 0 := by
  by_contra hn
  obtain ⟨S,hS,ho,hxS⟩ := _root_.mem_nhds_iff.mp
    (((e.open_source.eventually_mem hx).and (not_frequently.mp hn)))
  have hse : S ⊆ e.source := fun y hy => (hS hy).1
  have hp := IsOpen.measure_pos (Measure.addHaar : Measure E)
    (e.isOpen_image_of_subset_source ho hse) ⟨e x,x,hxS,rfl⟩
  apply hp.ne'
  exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _ (f':=fderiv ℝ e)
    (fun y hy => ((h.chart y (hse hy)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
    (fun y hy => Classical.byContradiction fun hne => (hS hy).2 ⟨hse hy,hne⟩)

private theorem regular_ext (h : RealPair e G) {x : E} (hx : x ∈ e.source)
    {u v : E → ℂ} (hu : ContinuousAt u x) (hv : ContinuousAt v x)
    (heq : ∀ y ∈ e.source, Surjective (fderiv ℝ e y) → u y = v y) : u x = v x := by
  by_contra hn
  obtain ⟨y,⟨hy,hne⟩,hneq⟩ := ((h.regular_frequently hx).and_eventually
    ((hu.ne_iff_eventually_ne hv).mp hn)).exists
  apply hneq
  apply heq y hy
  exact (LinearMap.equivOfDetNeZero (fderiv ℝ e y).toLinearMap hne).surjective

theorem flux_cr (h : RealPair e G) (hρ : ContDiff ℝ ∞ ρ) (z v : E) {x : E}
    (hx : x ∈ e.source) :
    flux b e G ρ z (Complex.I • v) x + kernelD e G ρ z x (Complex.I • v) =
    Complex.I * (flux b e G ρ z v x + kernelD e G ρ z x v) := by
  have hc (w : E) : ContinuousAt (fun y => flux b e G ρ z w y + kernelD e G ρ z y w) x :=
    (h.continuousAt_flux b hρ z w hx).add
      (((h.continuousAt_kernelD hρ (z,x) hx).comp
        (continuousAt_const.prodMk continuousAt_id)).clm_apply continuousAt_const)
  refine h.regular_ext hx (hc _) (continuousAt_const.mul (hc _)) ?_
  intro y hy hsur
  obtain ⟨u, rfl⟩ := hsur v
  obtain ⟨w, hw, hw'⟩ := h.intertwine y hy u
  simp only [Pi.mul_apply]
  rw [← hw, h.flux_apply b hρ z w hy, h.flux_apply b hρ z u hy, hw']
  simp [Complex.real_smul]
  ring

theorem flux_one (h : RealPair e G) (hρ : ContDiff ℝ ∞ ρ) (z v : E) {x : E}
    (hx : x ∈ e.source) :
    flux b e (fun _ => 1) ρ z v x + kernelD e (fun _ => 1) ρ z x v = 0 := by
  refine h.regular_ext hx (u:=fun y => flux b e (fun _ => 1) ρ z v y +
    kernelD e (fun _ => 1) ρ z y v) (v:=fun _ => 0)
    ((h.one.continuousAt_flux b hρ z v hx).add
      (((h.one.continuousAt_kernelD hρ (z,x) hx).comp
        (continuousAt_const.prodMk continuousAt_id)).clm_apply continuousAt_const))
    continuousAt_const ?_
  intro y hy hsur
  obtain ⟨u, rfl⟩ := hsur v
  rw [h.one.flux_apply b hρ z u hy]
  simp

end RealPair
end KahlerRigidity.AtlasInverse
