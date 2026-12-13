import PDEWeak.Extension
import KEBall.CegrellQuadraticMollifier
import Mathlib.Topology.UniformSpace.Dini

/-!
# Initial data for the parabolic Dirichlet problem

First replace a continuous PSH potential by the maximum of a small downward
translate and a sufficiently steep quadratic barrier. This gives a genuine
quadratic collar. Radial mollification changes its values there by a scalar
second moment only. Subtracting that moment and adding a small multiple of
the defining function gives smooth strictly PSH initial data with zero trace
and spatially constant boundary determinant.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff Topology
open KEBall.BedfordTaylor KEBall.Cegrell
open PshLines
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
open PshLines.Regularization.HolomorphicPullback

noncomputable section
namespace PDEWeak

variable {n : ℕ} {v : ComplexModel n → ℝ}

private theorem quadratic_nonpos {x : ComplexModel n} (hx : x ∈ closedBall (0 : ComplexModel n) 1) :
    ballQuadratic n x ≤ 0 := by
  have hx' := mem_closedBall_zero_iff.mp hx
  unfold ballQuadratic
  nlinarith [norm_nonneg x]

private theorem collar_slope (hv : Continuous v) (hb : EqOn v 0 (sphere (0 : ComplexModel n) 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ closedBall (0 : ComplexModel n) 1,
      c * ballQuadratic n x ≤ v x + ε := by
  let K := closedBall (0 : ComplexModel n) 1 ∩ {x | v x ≤ -ε}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le hv continuous_const)
  have hneg (x : ComplexModel n) (hx : x ∈ K) : ballQuadratic n x < 0 := by
    apply ballQuadratic_neg
    apply mem_ball_zero_iff.mpr
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp hx.1) ?_
    intro he
    have hz : v x = 0 := hb (mem_sphere_zero_iff_norm.mpr he)
    have hle : v x ≤ -ε := hx.2
    linarith
  have hq : Continuous (ballQuadratic n) := (continuous_norm.pow 2).sub continuous_const
  obtain ⟨M,hM⟩ := hK.bddAbove_image (hv.continuousOn.div hq.continuousOn
    (fun x hx => (hneg x hx).ne))
  refine ⟨max 1 M, one_pos.trans_le (le_max_left _ _), ?_⟩
  intro x hx
  by_cases h : v x ≤ -ε
  · have hxK : x ∈ K := ⟨hx,h⟩
    have hl : v x / ballQuadratic n x ≤ M := hM (mem_image_of_mem _ hxK)
    exact ((div_le_iff_of_neg (hneg x hxK)).mp (hl.trans (le_max_right 1 M))).trans
      (le_add_of_nonneg_right hε.le)
  · exact (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans (le_max_left _ _))
      (quadratic_nonpos hx)).trans (by linarith)

private theorem make_collar (hv : Continuous v)
    (hp : IsLocallyBoundedPshOn (⊤ : Opens (ComplexModel n)) v)
    (hb : EqOn v 0 (sphere (0 : ComplexModel n) 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : ComplexModel n → ℝ) (c : ℝ) (U : Set (ComplexModel n)),
      0 < c ∧ Continuous u ∧ IsLocallyBoundedPshOn (⊤ : Opens (ComplexModel n)) u ∧
      IsOpen U ∧ sphere (0 : ComplexModel n) 1 ⊆ U ∧ EqOn u (c • ballQuadratic n) U ∧
      ∀ x ∈ closedBall (0 : ComplexModel n) 1, |v x - u x| ≤ ε := by
  obtain ⟨c,hc,hc'⟩ := collar_slope hv hb hε
  let q := c • ballQuadratic n
  let u := fun x => max (v x + -ε) (q x)
  let U := {x | v x + -ε < q x}
  have hq : Continuous q :=
    continuous_const.mul ((continuous_norm.pow 2).sub continuous_const)
  have hpsh : IsLocallyBoundedPshOn (⊤ : Opens (ComplexModel n)) (ballQuadratic n) := by
    change IsLocallyBoundedPshOn (⊤ : Opens (ComplexModel n)) (fun x => ‖x‖ ^ 2 - 1)
    simpa only [sub_eq_add_neg] using locallyBoundedPsh_add_const
      (isLocallyBoundedPshOn_of_isSmoothPshOn (isSmoothPshOn_norm_sq (⊤ : Opens (ComplexModel n))))
      (-1)
  refine ⟨u,c,U,hc,(hv.add continuous_const).max hq,
    locallyBoundedPsh_max (locallyBoundedPsh_add_const hp (-ε))
      (locallyBoundedPsh_const_mul hpsh hc), isOpen_lt (hv.add continuous_const) hq, ?_,
    fun _ hx => max_eq_right (le_of_lt hx), ?_⟩
  · intro x hx
    change v x + -ε < c * (‖x‖ ^ 2 - 1)
    simpa only [hb hx, Pi.zero_apply, mem_sphere_zero_iff_norm.mp hx, one_pow, sub_self,
      mul_zero, zero_add, neg_lt_zero] using hε
  · intro x hx
    have hu : u x ≤ v x + ε := max_le (by linarith) (hc' x hx)
    have hl : v x + -ε ≤ u x := le_max_left _ _
    exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem smooth_collar {u : ComplexModel n → ℝ} (hu : Continuous u)
    (hp : IsLocallyBoundedPshOn (⊤ : Opens (ComplexModel n)) u)
    {c : ℝ} {U : Set (ComplexModel n)} (ho : IsOpen U)
    (hs : sphere (0 : ComplexModel n) 1 ⊆ U) (he : EqOn u (c • ballQuadratic n) U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ComplexModel n → ℝ, ContDiff ℝ ∞ p ∧
      (∀ x ∈ closedBall (0 : ComplexModel n) 1, (complexHessian p x).PosSemidef) ∧
      (∀ x ∈ sphere (0 : ComplexModel n) 1, p =ᶠ[𝓝 x] c • ballQuadratic n) ∧
      ∀ x ∈ closedBall (0 : ComplexModel n) 1, |u x - p x| < ε := by
  let B : Opens (ComplexModel n) := ⟨ball 0 2, isOpen_ball⟩
  have hi : closedBall (0 : ComplexModel n) 1 ⊆ (B : Set _) :=
    closedBall_subset_ball (by norm_num : (1:ℝ) < 2)
  obtain ⟨s,hs₀,hthick⟩ := (isCompact_sphere _ _).exists_cthickening_subset_open ho hs
  let R := min 1 (s/2)
  have hR : 0 < R := lt_min one_pos (by positivity)
  let K := closedBall (0 : ComplexModel n) 3
  have hK : IsCompact K := isCompact_closedBall _ _
  have hball (x : ComplexModel n) (hx : x ∈ B) : closedBall x R ⊆ K := by
    intro y hy
    apply mem_closedBall.mpr
    apply (dist_triangle y x 0).trans
    have h₁ : dist y x ≤ 1 := (mem_closedBall.mp hy).trans (min_le_left _ _)
    have h₂ : dist x 0 < 2 := mem_ball.mp hx
    linarith
  let k (j : ℕ) := explicitRadialKernel (n := n) R hR j
  let p (j : ℕ) := translationPairing volume (K.indicator u) (k j)
  have hI : Integrable (K.indicator u) volume := by
    rw [integrable_indicator_iff hK.measurableSet]
    exact hu.continuousOn.integrableOn_compact hK
  have hSmooth (j : ℕ) : ContDiff ℝ ∞ (p j) :=
    contDiff_translationPairing hI.locallyIntegrable (explicitRadialKernel_hasCompactSupport R hR j)
      (explicitRadialKernel_contDiff R hR j)
  have hDec : IsDecreasingApproximation B u p :=
    decreasing_explicitRegularization hp hR B.isOpen (Subset.rfl) (subset_univ _)
      hK (subset_univ _) hball
  have hlim : TendstoUniformlyOn p u atTop (closedBall (0 : ComplexModel n) 1) :=
    Antitone.tendstoUniformlyOn_of_forall_tendsto (isCompact_closedBall _ _)
      (fun j => (hSmooth j).continuous.continuousOn) (fun x hx => hDec.2.1 x (hi hx))
      hu.continuousOn (fun x hx => hDec.2.2 x (hi hx))
  let m (j : ℕ) := c * radialKernelSecondMoment n R hR j
  have hm : Tendsto m atTop (𝓝 0) := by
    simpa only [m, mul_zero] using (radialKernelSecondMoment_tendsto n hR).const_mul c
  obtain ⟨j,hj,hmj⟩ := ((Metric.tendstoUniformlyOn_iff.mp hlim _ (half_pos hε)).and
    (Metric.tendsto_nhds.mp hm _ (half_pos hε))).exists
  refine ⟨p j + (fun _ => -m j), (hSmooth j).add contDiff_const, ?_, ?_, ?_⟩
  · intro x hx
    have h2 : ContDiffAt ℝ 2 (p j) x :=
      ((hSmooth j).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffAt
    rw [complexHessian_add h2 contDiffAt_const, complexHessian_const, add_zero]
    exact (hDec.1 j).2.2 x (hi hx)
  · intro x hx
    filter_upwards [B.isOpen.mem_nhds (hi (sphere_subset_closedBall hx)),
      ball_mem_nhds x (half_pos hs₀)] with z hz hzx
    have hEq : p j z = c * (ballQuadratic n z + radialKernelSecondMoment n R hR j) := by
      rw [← translationPairing_ballQuadratic c hR j z]
      unfold p translationPairing
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y ∈ tsupport (fun y => k j (y - z))
      · have hyb : y ∈ closedBall z R := closedBall_subset_closedBall
          (shrinkingBump_rOut_le R hR j) (tsupport_explicitRadialKernel_translate_subset R hR j z hy)
        have hd : dist y x ≤ s := by
          apply (dist_triangle y z x).trans
          have hyz : dist y z ≤ s / 2 := (mem_closedBall.mp hyb).trans (min_le_right _ _)
          have hzx' := mem_ball.mp hzx
          linarith
        have hyU := hthick (mem_cthickening_of_dist_le y x s _ hx hd)
        rw [indicator_of_mem (hball z hz hyb), he hyU]
        rfl
      · have hzero : explicitRadialKernel R hR j (y - z) = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun y => k j (y - z)) hy
        simp only [k, hzero, mul_zero]
    change p j z + -m j = c * ballQuadratic n z
    rw [hEq]
    unfold m
    ring
  · intro x hx
    change |u x - (p j x + -m j)| < ε
    have h := hj x hx
    rw [Real.dist_eq] at h hmj
    rw [sub_zero] at hmj
    obtain ⟨h₁,h₂⟩ := abs_lt.mp h
    obtain ⟨h₃,h₄⟩ := abs_lt.mp hmj
    exact abs_lt.mpr ⟨by linarith,by linarith⟩

private theorem hessian_quadratic (x : ComplexModel n) (a : ℝ) :
    complexHessian (a • ballQuadratic n) x = (a : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have h2 : ContDiffAt ℝ 2 (fun z : ComplexModel n => ‖z‖ ^ 2) x :=
    (contDiff_norm_sq ℝ).contDiffAt
  have hq2 : ContDiffAt ℝ 2 (ballQuadratic n) x := h2.sub contDiffAt_const
  have he : ballQuadratic n = (fun z : ComplexModel n => ‖z‖ ^ 2) + (fun _ => -1) := by
    funext z
    exact sub_eq_add_neg _ _
  rw [complexHessian_smul hq2, he, complexHessian_add h2 contDiffAt_const,
    complexHessian_const, add_zero, complexHessian_norm_sq]

private theorem strict_approx (hv : Continuous v)
    (hp : IsLocallyBoundedPshOn (⊤ : Opens (ComplexModel n)) v)
    (hb : EqOn v 0 (sphere (0 : ComplexModel n) 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ComplexModel n → ℝ, ContDiff ℝ ∞ w ∧
      (∀ x ∈ closedBall (0 : ComplexModel n) 1, (complexHessian w x).PosDef) ∧
      (∃ a : ℝ, 0 < a ∧ ∀ x ∈ sphere (0 : ComplexModel n) 1, w =ᶠ[𝓝 x] a • ballQuadratic n) ∧
      ∀ x ∈ closedBall (0 : ComplexModel n) 1, dist (v x) (w x) < ε := by
  let δ := ε / 3
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨u,c,U,hc,hu,hpu,ho,hs,he,hm⟩ := make_collar hv hp hb hδ
  obtain ⟨p,hpS,hpH,heq,hlim⟩ := smooth_collar hu hpu ho hs he hδ
  have hq : ContDiff ℝ ∞ (ballQuadratic n) := (contDiff_norm_sq ℝ).sub contDiff_const
  refine ⟨p + δ • ballQuadratic n, hpS.add (hq.const_smul δ), ?_,
    ⟨c+δ, add_pos hc hδ, ?_⟩, ?_⟩
  · intro x hx
    have h₂ : (2 : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
    have hd : ContDiffAt ℝ 2 (δ • ballQuadratic n) x := ((hq.const_smul δ).of_le h₂).contDiffAt
    rw [complexHessian_add (hpS.of_le h₂).contDiffAt hd,
      hessian_quadratic]
    exact Matrix.PosDef.posSemidef_add (hpH x hx)
      (Matrix.PosDef.one.smul (show (0 : ℂ) < (δ : ℂ) by exact_mod_cast hδ))
  · intro x hx
    rw [add_smul]
    exact (heq x hx).add (Filter.EventuallyEq.rfl)
  · intro x hx
    rw [Real.dist_eq]
    change |v x - (p x + δ * ballQuadratic n x)| < ε
    have h₁ := abs_le.mp (hm x hx)
    have h₂ := abs_lt.mp (hlim x hx)
    have h₃ := mul_nonpos_of_nonneg_of_nonpos hδ.le (quadratic_nonpos hx)
    have h₄ : -δ ≤ δ * ballQuadratic n x := by
      unfold ballQuadratic
      nlinarith [mul_nonneg hδ.le (sq_nonneg ‖x‖)]
    have h₅ : ε = 3 * δ := by unfold δ; ring
    exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- Uniform approximation by globally smooth functions strictly PSH on the
closed ball. Each function equals a positive multiple of the defining
quadratic in a neighborhood of the sphere. -/
theorem do_initial_approx_collar (hv : Continuous v)
    (hp : IsLocallyBoundedPshOn (⊤ : Opens (ComplexModel n)) v)
    (hb : EqOn v 0 (sphere (0 : ComplexModel n) 1)) :
    ∃ w : ℕ → ComplexModel n → ℝ, (∀ j, ContDiff ℝ ∞ (w j)) ∧
      (∀ j, ∀ x ∈ closedBall (0 : ComplexModel n) 1, (complexHessian (w j) x).PosDef) ∧
      (∀ j, ∃ a : ℝ, 0 < a ∧ ∀ x ∈ sphere (0 : ComplexModel n) 1,
        w j =ᶠ[𝓝 x] a • ballQuadratic n) ∧
      TendstoUniformlyOn w v atTop (closedBall (0 : ComplexModel n) 1) := by
  let δ (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hδ (j : ℕ) : 0 < δ j := by unfold δ; positivity
  have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose w hw hpos hcol hd using fun j => strict_approx hv hp hb (hδ j)
  refine ⟨w,hw,hpos,hcol,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [hlim.eventually (Iio_mem_nhds hε)] with j hj
  exact fun x hx => (hd j x hx).trans hj

/-- Initial data for smooth compatible boundary approximations. The boundary
determinant can be matched by one scalar time derivative on the whole sphere. -/
theorem do_initial_approx_zero (hv : Continuous v)
    (hp : IsLocallyBoundedPshOn (⊤ : Opens (ComplexModel n)) v)
    (hb : EqOn v 0 (sphere (0 : ComplexModel n) 1)) :
    ∃ w : ℕ → ComplexModel n → ℝ, (∀ j, ContDiff ℝ ∞ (w j)) ∧
      (∀ j, ∀ x ∈ closedBall (0 : ComplexModel n) 1, (complexHessian (w j) x).PosDef) ∧
      (∀ j, EqOn (w j) 0 (sphere (0 : ComplexModel n) 1)) ∧
      (∀ j, ∃ A : ℝ, 0 < A ∧ ∀ x ∈ sphere (0 : ComplexModel n) 1,
        (complexHessian (w j) x).det.re = A) ∧
      TendstoUniformlyOn w v atTop (closedBall (0 : ComplexModel n) 1) := by
  obtain ⟨w,hw,hpos,hcol,hlim⟩ := do_initial_approx_collar hv hp hb
  refine ⟨w,hw,hpos,?_,?_,hlim⟩
  · intro j x hx
    obtain ⟨a,_,ha⟩ := hcol j
    rw [(ha x hx).eq_of_nhds]
    simp only [Pi.smul_apply, ballQuadratic, mem_sphere_zero_iff_norm.mp hx, one_pow,
      sub_self, smul_zero, Pi.zero_apply]
  · intro j
    obtain ⟨a,ha,he⟩ := hcol j
    refine ⟨a^n,pow_pos ha n,?_⟩
    intro x hx
    have hsecond : fderiv ℝ (fderiv ℝ (w j)) x = fderiv ℝ (fderiv ℝ (a • ballQuadratic n)) x :=
      (he x hx).fderiv.fderiv_eq
    have hH : complexHessian (w j) x = complexHessian (a • ballQuadratic n) x := by
      ext i k : 1
      simp only [complexHessian, realHessian_eq_fderiv, hsecond]
    rw [hH, hessian_quadratic, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Uniform approximation on the closed ball without a prescribed trace. -/
theorem do_initial_approx (hv : Continuous v)
    (hp : IsLocallyBoundedPshOn (⊤ : Opens (ComplexModel n)) v) :
    ∃ w : ℕ → ComplexModel n → ℝ, (∀ j, ContDiffOn ℝ ∞ (w j) (closedBall (0 : ComplexModel n) 1)) ∧
      (∀ j, ∀ x ∈ closedBall (0 : ComplexModel n) 1, (complexHessian (w j) x).PosDef) ∧
      TendstoUniformlyOn w v atTop (closedBall (0 : ComplexModel n) 1) := by
  let B : Opens (ComplexModel n) := ⟨ball 0 2, isOpen_ball⟩
  have hi : closedBall (0 : ComplexModel n) 1 ⊆ (B : Set _) :=
    closedBall_subset_ball (by norm_num : (1:ℝ) < 2)
  have hB : RelativelyCompactIn B ⊤ :=
    ⟨(isCompact_closedBall (0 : ComplexModel n) 2).of_isClosed_subset isClosed_closure
      (closure_minimal ball_subset_closedBall isClosed_closedBall), subset_univ _⟩
  obtain ⟨p,hp'⟩ := exists_decreasingMollifierApproximation hp hB
  let δ (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hδ (j : ℕ) : 0 < δ j := by unfold δ; positivity
  have ha : Antitone δ := fun _ _ hij => one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let q := fun x : ComplexModel n => ‖x‖ ^ 2
  let w (j : ℕ) := p j + δ j • q
  have hs (j : ℕ) : ContDiffOn ℝ ∞ (w j) (closedBall (0 : ComplexModel n) 1) :=
    ((hp'.1 j).1.mono hi).add ((contDiff_norm_sq ℝ).contDiffOn.const_smul (δ j))
  refine ⟨w,hs,?_,?_⟩
  · intro j x hx
    have h₂ : (2 : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
    have hq : ContDiffAt ℝ 2 q x := (contDiff_norm_sq ℝ).contDiffAt
    have hp₂ := ((hp'.1 j).1.contDiffAt (B.isOpen.mem_nhds (hi hx))).of_le h₂
    unfold w
    have hd : ContDiffAt ℝ 2 (δ j • q) x := hq.const_smul (δ j)
    rw [complexHessian_add hp₂ hd, complexHessian_smul hq,
      show complexHessian q x = 1 from complexHessian_norm_sq x]
    exact Matrix.PosDef.posSemidef_add ((hp'.1 j).2.2 x (hi hx))
      (Matrix.PosDef.one.smul (show (0 : ℂ) < (δ j : ℂ) by exact_mod_cast hδ j))
  · apply Antitone.tendstoUniformlyOn_of_forall_tendsto (isCompact_closedBall _ _)
      (fun j => (hs j).continuousOn) _ hv.continuousOn
    · intro x hx
      simpa only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero] using
        (hp'.2.2 x (hi hx)).add (hlim.mul_const (q x))
    · intro x hx i j hij
      exact add_le_add (hp'.2.1 x (hi hx) hij)
        (mul_le_mul_of_nonneg_right (ha hij) (sq_nonneg ‖x‖))

end PDEWeak
