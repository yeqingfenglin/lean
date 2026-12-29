import CheegerColding.BochnerGreen

/-!
# An averaged Hessian estimate without a smooth Laplacian cutoff

Add the weak comparison test to the Green identity. The first derivative
of a smooth cutoff suffices in the Caccioppoli term, while the poorly
controlled radial second derivative has the favorable sign.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate

section Integration
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {U V : Set Z}

private theorem integrate_bochner_tests (hV : MeasurableSet V) (hUV : U ⊆ V)
    (hfin : μ V ≠ ⊤)
    {B T G F : Z → ℝ} (hB : IntegrableOn B V μ) (hBn : ∀ x, 0 ≤ B x)
    (hT : Integrable T μ) (hT0 : ∀ x ∉ V, T x = 0) (hTi : 0 ≤ ∫ x, T x ∂μ)
    (hG : Integrable G μ) (hG0 : ∀ x ∉ V, G x = 0) (hGi : (∫ x, G x ∂μ) = 0)
    (hF : IntegrableOn F V μ) {δ A K : ℝ} (hδ : 0 < δ)
    (hle : ∀ᵐ x ∂μ, x ∈ V → 2*δ * B x + δ*T x ≤
       G x + (A * F x + K)) :
    2*δ * (∫ x in U, B x ∂μ) ≤ A * (∫ x in V, F x ∂μ) + K * μ.real V := by
  have hI : IntegrableOn (fun _ => K) V μ := integrableOn_const hfin
  have hAK : IntegrableOn (fun x => A * F x + K) V μ := (hF.const_mul A).add hI
  have hi := setIntegral_mono_on_ae ((hB.const_mul (2*δ)).add (hT.integrableOn.const_mul δ))
    (hG.integrableOn.add ((hF.const_mul A).add hI)) hV hle
  simp only [Pi.add_apply] at hi
  rw [integral_add (hB.const_mul _) (hT.integrableOn.const_mul _),
    integral_add hG.integrableOn hAK,integral_add (hF.const_mul _) hI,
    integral_const_mul,integral_const_mul,integral_const_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero hT0,
    setIntegral_eq_integral_of_forall_compl_eq_zero hG0,hGi,zero_add,setIntegral_const,
    smul_eq_mul,mul_comm (μ.real V)] at hi
  exact (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hB (Eventually.of_forall hBn) (Eventually.of_forall (fun _ hx => hUV hx)))
    (by positivity)).trans ((le_add_of_nonneg_right (mul_nonneg hδ.le hTi)).trans hi)

end Integration

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem hessianSq_nonneg (D : LeviCivitaData g) (u : X → ℝ) (x : X) :
    0 ≤ hessianSq D u x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem bochner_pointwise (D : LeviCivitaData g)
    {k M : ℝ} (hRic : ∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v)
    {u : X → ℝ} (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ u)
    (x : X) (hh : ∀ᶠ y in 𝓝 x, D.laplacian u y = 0)
    (hg : g.tangentNorm x (D.gradient u x) ≤ M) :
    2*hessianSq D u x ≤ D.laplacian (energy D u) x + 2*(m:ℝ)*k^2*M^2 := by
  have hz : D.laplacian u =ᶠ[𝓝 x] fun _ => (0:ℝ) := hh
  have hE : energy D u x ≤ M^2 := by
    rw [← gradNorm_sq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hg _
  unfold energy at hE ⊢
  unfold hessianSq
  rw [D.bochner_identity hu,Poincare.mvfderiv_eq_of_eventuallyEq hz,mvfderiv_const,zero_apply]
  linarith only [hRic x (D.gradient u x),
    mul_le_mul_of_nonneg_left hE (show 0 ≤ 2 * (m:ℝ)*k^2 by positivity)]

set_option maxHeartbeats 1200000 in
/-- An integrated estimate from a one-sided Laplacian bound and a
quadratic mean error. Both harmonic and Poisson applications use this
form of the estimate. -/
theorem laplacian_ball_estimate (D : LeviCivitaData g) (hm : 0 < m)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {k : ℝ} (hk : 0 ≤ k)
    (hRic : ∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v)
    {o : X} {R K δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    {E H : X → ℝ} (hE : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ E) (hEc : HasCompactSupport E)
    (hH : Continuous H) (hHn : ∀ x, 0 ≤ H x) (hK : 0 ≤ K)
    (hl : ∀ x ∈ ball o (R+6), 2*H x ≤ D.laplacian E x + K) :
    2*δ * (∫ x in ball o R, H x ∂g.volumeMeasure) ≤
      bochnerCost fixedProfile.L ((m:ℝ)*(1+k)) *
        (∫ x in ball o (R+6), (E x - 1)^2 ∂g.volumeMeasure) +
      (bochnerCost fixedProfile.L ((m:ℝ)*(1+k))*δ^2 + K^2) *
        g.volumeMeasure.real (ball o (R+6)) := by
  let _ : ProperSpace X := proper_of_complete hc hd
  let P := fixedProfile
  let C := (m:ℝ)*(1+k)
  let A := bochnerCost P.L C
  let V := ball o (R+6)
  let r := fun x => (g.edist o x).toReal
  let χ := P.shift R ∘ r
  let B := fun x => χ x * H x
  let μ := g.volumeMeasure
  have hr (x) : r x = dist x o := by rw [dist_comm,hd]
  obtain ⟨η,hη,_,hs,hq,h1,hgη⟩ := P.smooth_cutoff D hd o (R+2)
  have hbs : Continuous B := ((P.shift_smooth R).continuous.comp
    (g.continuous_toReal_edist o)).mul hH
  have hI {f : X → ℝ} (hf : Continuous f) : IntegrableOn f V μ :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall o (R+6))).mono_set
      ball_subset_closedBall
  have hF := hI ((hE.continuous.sub (continuous_const (y := (1:ℝ)))).pow 2)
  have hBn (x) : 0 ≤ B x := mul_nonneg (P.range _).1 (hHn x)
  have hb (x) (hx : x ∉ V) : R+2 < (g.edist o x).toReal := by
    change R+2 < r x
    rw [hr]
    have : R+6 ≤ dist x o := le_of_not_gt hx
    linarith only [this]
  have hη0 (x) (hx : x ∉ V) : η x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h =>
      hx (closedBall_subset_ball (show R+2+3 < R+6 by linarith) (hs h))
  obtain ⟨hT,hTc⟩ := P.annulusTest_integrable D hd hc o R C hδ hE hEc
  have hTi : 0 ≤ ∫ x, P.annulusTest D o R δ C E x ∂μ := by
    have htest : RayTest D o 1 ((m:ℝ)*((1:ℝ)⁻¹+k)) (P.annulusTest D o R δ C E) := by
      rw [inv_one]
      exact P.annulusTest_ray D o C hR hδ hE
    exact integral_rayTest_nonneg D hm hc hk zero_lt_one hRic o hT hTc htest
  obtain ⟨hG,hGi⟩ := P.greenTerm_integral D o R hδ hη hE hEc
  have heq : (∫ x in ball o R, H x ∂μ) = ∫ x in ball o R, B x ∂μ := by
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    have hχ : χ x = 1 := P.one _ (by rw [hr]; linarith only [mem_ball.mp hx])
    simp [B,hχ]
  rw [heq]
  apply integrate_bochner_tests measurableSet_ball (ball_subset_ball (by linarith : R ≤ R+6))
    measure_ball_lt_top.ne (hI hbs) hBn hT
    (fun x hx => P.annulusTest_zero D o R δ C E x (hb x hx)) hTi hG
    (fun x hx => P.greenTerm_zero D o R δ η E x (hb x hx) (hη0 x hx)) hGi hF hδ
  filter_upwards [ae_radialPair_le D o] with x hx hxV
  have ha : |g.inner x (D.gradient η x) (D.gradient E x)| ≤
      2*P.L * g.tangentNorm x (D.gradient E x) := by
    rw [D.inner_gradient]
    exact (D.abs_mvfderiv_le_gradient_norm η x _).trans
      (mul_le_mul_of_nonneg_right (hgη x) (Real.sqrt_nonneg _))
  have he : η x * P.fall R (r x) = P.fall R (r x) := by
    by_cases h : x ∈ closedBall o (R+2)
    · rw [h1 x h,one_mul]
    · have hx' : R+2 < r x := by rw [hr]; exact not_le.mp h
      rw [P.fall_zero (.inr hx'),mul_zero]
  have hlap := hl x hxV
  have h := bochner_test_algebra (s := E x) hδ
    (show 0 ≤ g.tangentNorm x (D.gradient E x) from Real.sqrt_nonneg _)
    (hx E) ha P.pos.le (P.fall_bounds _ _).1 (P.fall_bounds _ _).2
    (P.fall_deriv_le R (r x)) he (hq x).1 (hq x).2 (show 0 ≤ C by unfold C; positivity)
    hK (show 0 ≤ χ x from (P.range _).1)
    (P.range _).2 (hHn x) hlap
  dsimp only at h
  rw [gradNorm_sq] at h
  change 2*δ * (χ x * H x) + δ * P.annulusTest D o R δ C E x ≤
    P.greenTerm D o R δ η E x + (A * (E x - 1)^2 + (A*δ^2+K^2))
  rw [← mul_assoc (2*δ)]
  exact h.trans_eq (by
    change P.greenTerm D o R δ η E x + (A * ((E x-1)^2 + δ^2) + K^2) = _
    ring)

set_option maxHeartbeats 1200000 in
/-- A local quantitative Hessian estimate. The parameter δ is free.
The right side involves the L² error of the *squared* gradient, a term
of order δ², and the square of the Ricci error. -/
theorem harmonic_hessian_ball (D : LeviCivitaData g) (hm : 0 < m)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {k : ℝ} (hk : 0 ≤ k)
    (hRic : ∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v)
    {o : X} {R M δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    {u : X → ℝ} (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ u) (huc : HasCompactSupport u)
    (hh : ∀ x ∈ ball o (R+6), D.laplacian u x = 0)
    (hg : ∀ x ∈ ball o (R+6), g.tangentNorm x (D.gradient u x) ≤ M) :
    2*δ * (∫ x in ball o R, hessianSq D u x ∂g.volumeMeasure) ≤
      bochnerCost fixedProfile.L ((m:ℝ)*(1+k)) *
        (∫ x in ball o (R+6), (energy D u x - 1)^2 ∂g.volumeMeasure) +
      (bochnerCost fixedProfile.L ((m:ℝ)*(1+k))*δ^2 + (2*(m:ℝ)*k^2*M^2)^2) *
        g.volumeMeasure.real (ball o (R+6)) := by
  apply laplacian_ball_estimate D hm hc hd hk hRic hR hδ (smooth_energy D hu)
    (D.hasCompactSupport_inner_gradient huc u) (D.contMDiff_hessian_normSq hu).continuous
    (hessianSq_nonneg D u) (by positivity : 0 ≤ 2*(m:ℝ)*k^2*M^2)
  intro x hx
  exact bochner_pointwise D hRic hu x
    (by filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hh y hy) (hg x hx)

end CheegerColding
