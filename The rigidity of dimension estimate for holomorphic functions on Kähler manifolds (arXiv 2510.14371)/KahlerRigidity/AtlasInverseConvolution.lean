import KahlerRigidity.AtlasInverseFlux

/-!
# Local signed convolutions in a possibly singular chart

The distributional Piola identity makes each convolution holomorphic on
an inner ball. The signed mass is constant there, with no rank assumption.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff

namespace KahlerRigidity.AtlasInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  {e : OpenPartialHomeomorph E E} {G : E → ℂ} {ρ : E → ℝ} {m : ℕ}

variable {o z : E} {r : ℝ}

def region (e : OpenPartialHomeomorph E E) (o : E) (r : ℝ) : Set E :=
  e.symm '' closedBall o (3*r)

/-- The outer ball keeps all integrands away from the chart boundary. -/
structure Window (e : OpenPartialHomeomorph E E) (o : E) (r : ℝ) : Prop where
  pos : 0 < r
  sub : closedBall o (3*r) ⊆ e.target

namespace Window

theorem compact (a : Window e o r) : IsCompact (region e o r) := by
  let := FiniteDimensional.proper ℝ E
  exact (isCompact_closedBall o (3*r)).image_of_continuousOn (e.symm.continuousOn.mono a.sub)

omit [NormedSpace ℂ E] [FiniteDimensional ℝ E] in
theorem source (a : Window e o r) : region e o r ⊆ e.source := by
  rintro x ⟨y,hy,rfl⟩
  exact e.map_target (a.sub hy)

omit [NormedSpace ℂ E] [FiniteDimensional ℝ E] in
theorem image (a : Window e o r) {x : E} (hx : x ∈ region e o r) :
    e x ∈ closedBall o (3*r) := by
  obtain ⟨y,hy,rfl⟩ := hx
  rwa [e.right_inv (a.sub hy)]

omit [NormedSpace ℂ E] [FiniteDimensional ℝ E] in
theorem target (a : Window e o r) : ball o r ⊆ e.target := by
  intro x hx
  exact a.sub (mem_closedBall.mpr (by linarith [mem_ball.mp hx, a.pos]))

omit [NormedSpace ℂ E] [FiniteDimensional ℝ E] in
theorem nhds (a : Window e o r) {x : E} (hx : x ∈ e.source) (hz : e x ∈ ball o r) :
    region e o r ∈ 𝓝 x := by
  have hh : e x ∈ ball o (3*r) := mem_ball.mpr (by linarith [mem_ball.mp hz,a.pos])
  filter_upwards [e.open_source.eventually_mem hx,
    (e.continuousAt hx).eventually (isOpen_ball.eventually_mem hh)] with y hy hy'
  exact ⟨e y,ball_subset_closedBall hy',e.left_inv hy⟩

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The local version of integration by parts for the translated kernel. -/
theorem integral_flux (b : Module.Basis (Fin (m+1)) ℝ E) (a : Window e o r)
    (h : RealPair e G) (hρ : ContDiff ℝ ∞ ρ) (hs : ∀ t, r ≤ ‖t‖ → ρ t = 0)
    (hz : z ∈ ball o r) (v : E) :
    (∫ x in region e o r, flux b e G ρ z v x ∂μ) = 0 := by
  let φ := e.source.indicator (test e G ρ z)
  have heq {x : E} (hx : x ∈ e.source) : φ =ᶠ[𝓝 x] test e G ρ z := by
    filter_upwards [e.open_source.eventually_mem hx] with y hy
    exact indicator_of_mem hy _
  have hsub : tsupport φ ⊆ region e o r := by
    apply closure_minimal _ a.compact.isClosed
    intro x hx
    by_cases hx' : x ∈ e.source
    · have hlt : dist (e x) z < r := by
        by_contra! hn
        rw [dist_comm,dist_eq_norm] at hn
        exact hx (by simp [φ, hx',test,hs _ hn])
      exact ⟨e x,mem_closedBall.mpr (by
        linarith [dist_triangle (e x) z o, mem_ball.mp hz,a.pos]),e.left_inv hx'⟩
    exact (hx (indicator_of_notMem hx' _)).elim
  have hc : ContDiff ℝ ∞ φ := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact (h.smooth_test hρ z (a.source (hsub hx))).congr_of_eventuallyEq
        (heq (a.source (hsub hx)))
    exact (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hx)
  have hi := piola_integral b (μ:=μ) hc (a.compact.of_isClosed_subset
    (isClosed_tsupport φ) hsub) (fun x hx => h.chart _ (a.source (hsub hx))) v
  rw [← integral_indicator a.compact.measurableSet,← hi]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  dsimp only
  by_cases hx : x ∈ region e o r
  · rw [indicator_of_mem hx, (heq (a.source hx)).fderiv_eq]
    rfl
  rw [indicator_of_notMem hx, fderiv_of_notMem_tsupport ℝ (mt (@hsub x) hx)]
  rfl

end Window

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

def convolution (μ : Measure E) (e : OpenPartialHomeomorph E E) (G : E → ℂ)
    (ρ : E → ℝ) (S : Set E) (z : E) : ℂ :=
  ∫ x in S, weight e ρ z x • G x ∂μ

def mass (μ : Measure E) (e : OpenPartialHomeomorph E E) (ρ : E → ℝ)
    (S : Set E) (z : E) : ℝ :=
  ∫ x in S, weight e ρ z x ∂μ

namespace RealPair

variable {S : Set E}

omit [FiniteDimensional ℝ E] in
theorem weight_int (h : RealPair e G) (hρ : ContDiff ℝ ∞ ρ) (hS : IsCompact S)
    (he : S ⊆ e.source) (z : E) : IntegrableOn (weight e ρ z) S μ :=
  ContinuousOn.integrableOn_compact hS (fun _ hx =>
    (h.continuousAt_weight hρ z (he hx)).continuousWithinAt)

omit [FiniteDimensional ℝ E] in
theorem convolution_int (h : RealPair e G) (hρ : ContDiff ℝ ∞ ρ) (hS : IsCompact S)
    (he : S ⊆ e.source) (z : E) : IntegrableOn (fun x => weight e ρ z x • G x) S μ :=
  ContinuousOn.integrableOn_compact hS (fun _ hx =>
    ((h.continuousAt_weight hρ z (he hx)).smul
      (h.smooth _ (he hx)).continuousAt).continuousWithinAt)

omit [FiniteDimensional ℝ E] in
theorem kernelD_int (h : RealPair e G) (hρ : ContDiff ℝ ∞ ρ) (hS : IsCompact S)
    (he : S ⊆ e.source) (z : E) : IntegrableOn (kernelD e G ρ z) S μ :=
  ContinuousOn.integrableOn_compact hS (fun x hx =>
    ((h.continuousAt_kernelD hρ (z,x) (he hx)).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)

theorem convolution_hasFDerivAt (h : RealPair e G) (hρ : ContDiff ℝ ∞ ρ) (hS : IsCompact S)
    (he : S ⊆ e.source) (z : E) :
    HasFDerivAt (convolution μ e G ρ S) (∫ x in S, kernelD e G ρ z x ∂μ) z := by
  let := FiniteDimensional.proper ℝ E
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z 1).prod hS).exists_bound_of_continuousOn
    (f:=fun q : E × E => kernelD e G ρ q.1 q.2)
    (fun p hp => (h.continuousAt_kernelD hρ p (he hp.2)).continuousWithinAt)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun y x => weight e ρ y x • G x) (F':=kernelD e G ρ) (μ:=μ.restrict S)
    (closedBall_mem_nhds z one_pos)
    (Eventually.of_forall (fun y => (h.convolution_int hρ hS he y).aestronglyMeasurable))
    (h.convolution_int hρ hS he z) (h.kernelD_int hρ hS he z).aestronglyMeasurable
    (bound:=fun _ => C) ?_ (integrable_const _) ?_
  · filter_upwards [ae_restrict_mem hS.measurableSet] with x hx y hy
    exact hC (y,x) ⟨hy,hx⟩
  filter_upwards with x y _
  have hd := ((hρ.differentiable (by simp) (y - e x)).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜:=ℝ) y).sub_const (e x))).smul_const (jac e x • G x)
  simpa [kernelD, weight, mul_smul, Function.comp] using hd

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem complex_of_cr {D : E →L[ℝ] ℂ} {H : E → ℂ} (hD : HasFDerivAt H D z)
    (hI : ∀ v, D (Complex.I • v) = Complex.I * D v) : DifferentiableAt ℂ H z := by
  let L : E →L[ℂ] ℂ := {
    toFun := D
    map_add' := map_add D
    map_smul' := by
      intro c v
      change D (c • v) = c * D v
      conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul, Complex.coe_smul,
        Complex.coe_smul, map_add, map_smul, map_smul, hI]
      rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im]
    cont := D.continuous }
  exact (hasFDerivAt_of_restrictScalars ℝ (f':=L) hD rfl).differentiableAt

private theorem kernelD_apply (b : Module.Basis (Fin (m+1)) ℝ E)
    (a : Window e o r) (h : RealPair e G) (hρ : ContDiff ℝ ∞ ρ)
    (hs : ∀ t, r ≤ ‖t‖ → ρ t = 0) (hz : z ∈ ball o r) (v : E) :
    (∫ x in region e o r, kernelD e G ρ z x ∂μ) v =
    ∫ x in region e o r, flux b e G ρ z v x + kernelD e G ρ z x v ∂μ := by
  have hD : Integrable (kernelD e G ρ z) (μ.restrict (region e o r)) :=
    h.kernelD_int hρ a.compact a.source z
  have hF : IntegrableOn (flux b e G ρ z v) (region e o r) μ :=
    ContinuousOn.integrableOn_compact a.compact (fun _ hx =>
      (h.continuousAt_flux b hρ z v (a.source hx)).continuousWithinAt)
  rw [ContinuousLinearMap.integral_apply hD, integral_add hF (hD.apply_continuousLinearMap v),
    a.integral_flux b h hρ hs hz v, zero_add]

/-- Signed convolution is holomorphic for a real pair. -/
theorem convolution_holomorphic (b : Module.Basis (Fin (m+1)) ℝ E)
    (a : Window e o r) (h : RealPair e G) (hρ : ContDiff ℝ ∞ ρ)
    (hs : ∀ t, r ≤ ‖t‖ → ρ t = 0) (hz : z ∈ ball o r) :
    DifferentiableAt ℂ (convolution μ e G ρ (region e o r)) z := by
  refine complex_of_cr (h.convolution_hasFDerivAt hρ a.compact a.source z) ?_
  intro v
  rw [h.kernelD_apply b a hρ hs hz, h.kernelD_apply b a hρ hs hz, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem a.compact.measurableSet] with x hx
  exact h.flux_cr b hρ z v (a.source hx)

/-- Conservation of signed mass follows by the same argument applied
to the constant function, for which all first derivatives vanish. -/
theorem mass_eq (b : Module.Basis (Fin (m+1)) ℝ E)
    (a : Window e o r) (h : RealPair e G) (hρ : ContDiff ℝ ∞ ρ)
    (hs : ∀ t, r ≤ ‖t‖ → ρ t = 0) {z' : E} (hz : z ∈ ball o r) (hz' : z' ∈ ball o r) :
    mass μ e ρ (region e o r) z = mass μ e ρ (region e o r) z' := by
  let F := convolution μ e (fun _ => 1) ρ (region e o r)
  have hF (w : E) : F w = (mass μ e ρ (region e o r) w : ℂ) := by
    simp [F, convolution, mass, Complex.real_smul, integral_complex_ofReal]
  have hd (w : E) (hw : w ∈ ball o r) : HasFDerivAt F (0 : E →L[ℝ] ℂ) w := by
    convert h.one.convolution_hasFDerivAt (μ:=μ) hρ a.compact a.source w using 1
    ext v
    rw [h.one.kernelD_apply b a hρ hs hw]
    symm
    change _ = (0:ℂ)
    rw [← integral_zero (μ:=μ.restrict (region e o r)) (G:=ℂ)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem a.compact.measurableSet] with x hx
    exact h.flux_one b hρ w v (a.source hx)
  apply Complex.ofReal_injective
  rw [← hF,← hF]
  exact (convex_ball o r).is_const_of_fderivWithin_eq_zero
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffOn w hw))
    hz hz'

end RealPair
end KahlerRigidity.AtlasInverse
