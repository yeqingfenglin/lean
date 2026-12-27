import InteriorCMA.GreenRegularity
import InteriorCMA.MixedPositive
import InteriorCMA.DensityMean
import InteriorCMA.Charts
import Mathlib.Analysis.MeanInequalities

/-!
# The mixed trace test for classical solutions

The arithmetic–geometric mean applied to the spectrum of a congruence
gives the mixed trace lower bound. The Green average commutes with every
constant-coefficient real linear functional of the complex Hessian.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
open Metric Set MeasureTheory Matrix
open scoped ComplexOrder MatrixOrder Matrix
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
open PshLines (realHessian_eq_fderiv)
noncomputable section
namespace InteriorCMA
open Regularity
variable {n : ℕ} {U M : Herm n} {a : ℝ}

theorem det_to_mixed (hn : 0 < n) (hu : U.PosSemidef) (ha : 0 ≤ a)
    (hdet : a^n ≤ U.det.re) (hm : M.PosDef) (hm1 : M.det = 1) :
    (n:ℝ) * a ≤ (M * U).trace.re := by
  let S := CFC.sqrt M
  have hp : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hsq : S * S = M := by
    rw [← sq]
    exact CFC.sq_sqrt M hm.posSemidef.nonneg
  let B := S * U * S
  have hb : B.PosSemidef := by
    simpa only [B, hp.isHermitian.eq] using hu.mul_mul_conjTranspose_same S
  have hd : B.det = U.det := by
    unfold B
    rw [Matrix.det_mul_comm,← Matrix.mul_assoc,hsq,Matrix.det_mul,hm1,one_mul]
  have ht : B.trace = (M * U).trace := by
    unfold B
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hsq]
  let b := hb.isHermitian.eigenvalues
  have hs : (∑ i, b i) = (M * U).trace.re := by
    rw [← ht,hb.isHermitian.trace_eq_sum_eigenvalues,← RCLike.ofReal_sum]
    rfl
  have hl : a^n ≤ ∏ i, b i := by
    rw [← hd,hb.isHermitian.det_eq_prod_eigenvalues,← RCLike.ofReal_prod] at hdet
    exact hdet
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1) b
    (fun _ _ => zero_le_one) (by simpa using hpos) (fun i _ => hb.eigenvalues_nonneg i)
  simp only [Real.rpow_one, Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,one_mul,hs] at h
  have hroot := Real.rpow_le_rpow (pow_nonneg ha n) hl (inv_pos.mpr hpos).le
  rw [Real.pow_rpow_inv_natCast ha hn.ne'] at hroot
  rw [mul_comm]
  exact (le_div_iff₀ hpos).mp (hroot.trans h)

theorem mixed_iff_det (hn : 0 < n) (hu : U.IsHermitian) (ha : 0 ≤ a) :
    (∀ M : Herm n, M.PosDef → M.det = 1 → (n:ℝ) * a ≤ (M * U).trace.re) ↔
      U.PosSemidef ∧ a^n ≤ U.det.re := by
  constructor
  · intro h
    have hp := mixed_positive hn hu ha h
    exact ⟨hp,mixed_trace_det hn hp ha h⟩
  · exact fun h _ hm hm1 => det_to_mixed hn h.1 ha h.2 hm hm1

abbrev Bilinear (n : ℕ) := ComplexModel n →L[ℝ] ComplexModel n →L[ℝ] ℝ

def complexPart (H : Bilinear n) : Herm n := fun j k =>
  ((H (coordinateVector j) (coordinateVector k) +
      H (Complex.I • coordinateVector j) (Complex.I • coordinateVector k) : ℝ) : ℂ) / 4 +
    Complex.I * ((H (coordinateVector j) (Complex.I • coordinateVector k) -
      H (Complex.I • coordinateVector j) (coordinateVector k) : ℝ) : ℂ) / 4

theorem complexPart_eq (u : ComplexModel n → ℝ) (x : ComplexModel n) :
    complexPart (fderiv ℝ (fderiv ℝ u) x) = complexHessian u x := by
  ext i j : 1
  simp only [complexPart,complexHessian,realHessian_eq_fderiv]

def testTrace (M : Herm n) : Bilinear n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun H => (M * complexPart H).trace.re
    map_add' := by
      intro H K
      have he : complexPart (H+K) = complexPart H + complexPart K := by
        ext i j : 1
        simp only [complexPart, _root_.add_apply,Matrix.add_apply,
          Complex.ofReal_add,Complex.ofReal_sub]
        ring
      rw [he,Matrix.mul_add,Matrix.trace_add,Complex.add_re]
    map_smul' := by
      intro a H
      have he : complexPart (a • H) = a • complexPart H := by
        ext i j : 1
        simp only [complexPart,_root_.smul_apply,Matrix.smul_apply,
          Complex.real_smul,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul]
        ring
      rw [he,Matrix.mul_smul,Matrix.trace_smul,Complex.smul_re]
      rfl }

theorem testTrace_eq (M : Herm n) (u : ComplexModel n → ℝ) (x : ComplexModel n) :
    testTrace M (fderiv ℝ (fderiv ℝ u) x) = (M * complexHessian u x).trace.re := by
  rw [← complexPart_eq]
  rfl

theorem mixed_commutes (M : Herm n) {u : ComplexModel n → ℝ}
    (h : ContDiff ℝ 2 u) {t : ℝ} (ht : 0 < t) (x : ComplexModel n) :
    (M * averageHessian u t x).trace.re =
      green (fun z => (M * complexHessian u z).trace.re) t x := by
  have h' := h.fderiv_right (m := 1) (by norm_num)
  obtain ⟨hd,hc⟩ := contDiff_one_iff_fderiv.mp h'
  have he : fderiv ℝ (green u t) = G (fderiv ℝ u) t := by
    rw [← G_real h.continuous ht.le]
    exact funext fun z => (G_deriv (h.differentiable (by norm_num)) h'.continuous t z).fderiv
  unfold averageHessian
  rw [← testTrace_eq,he,(G_deriv hd hc t x).fderiv,G_proj hc ht.le]
  simp_rw [testTrace_eq]

/-- Averaged mixed trace inequalities on a classical chart, without any
prior inequality for the Green averages. -/
theorem classical_mixed (hn : 0 < n) {u g : ComplexModel n → ℝ}
    (hu : ContDiff ℝ 2 u) (hg : Continuous g) {o : ComplexModel n}
    (he : ∀ y ∈ ball o 2, (complexHessian u y).PosSemidef ∧ 0 ≤ g y ∧
      g y ^ n ≤ (complexHessian u y).det.re)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1/2)
    {x : ComplexModel n} (hx : x ∈ closedBall o 1)
    (M : Herm n) (hm : M.PosDef) (hm1 : M.det = 1) :
    (n:ℝ) * green g t x ≤ (M * averageHessian u t x).trace.re := by
  rw [mixed_commutes M hu ht x]
  let F (y : ComplexModel n) := (M * complexHessian u y).trace.re
  have hc : Continuous F := by
    have hc := (hu.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
    have h := (testTrace M).continuous.comp hc
    simp only [Function.comp_def,testTrace_eq] at h
    exact h
  change (n:ℝ) * green g t x ≤ green F t x
  unfold green
  rw [mul_left_comm (n:ℝ),← intervalIntegral.integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_on_of_le_Ioo ht.le
    ((radial_integrable hg _ _).const_mul _) (radial_integrable hc _ _)
  intro s hs
  rw [mul_left_comm (n:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hs.1.le
  unfold ballMean
  rw [setAverage_eq,setAverage_eq,smul_eq_mul,smul_eq_mul,mul_left_comm (n:ℝ),← integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply setIntegral_mono_on
    (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop))
    (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop))
    measurableSet_closedBall
  intro y hy
  obtain ⟨hp,hg',hdet⟩ := he _ (interior_inclusion hx ht1 (shifted_mem hs hy))
  exact det_to_mixed hn hp hg' hdet hm hm1


open Filter
open scoped Topology

variable {o x : ComplexModel n} {t : ℝ}

theorem green_density_limit {g : ComplexModel n → ℝ}
    {f : ℕ → ComplexModel n → ℝ} {B : ℝ}
    (hf : ∀ j, Continuous (f j))
    (hb : ∀ j, ∀ y ∈ ball o 2, 0 ≤ f j y ∧ f j y ≤ B)
    (hlim : ∀ᵐ y ∂volume.restrict (ball o 2), Tendsto (fun j => f j y) atTop (𝓝 (g y)))
    (ht : 0 < t) (ht1 : t ≤ 1/2) (hx : x ∈ closedBall o 1) :
    Tendsto (fun j => green (f j) t x) atTop (𝓝 (green g t x)) := by
  have hsub {s : ℝ} (hs : s ∈ Ioo 0 t) :
      closedBall x s ⊆ ball o 2 :=
    (closedBall_subset_closedBall hs.2.le).trans (interior_inclusion hx ht1)
  simp only [green,intervalIntegral.integral_of_le ht.le,integral_Ioc_eq_integral_Ioo]
  apply Tendsto.const_mul
  apply tendsto_integral_filter_of_dominated_convergence (fun s : ℝ => s * B) _ _
    (show IntegrableOn (fun s : ℝ => s * B) (Ioo 0 t) volume from
      ((continuous_id.mul continuous_const).continuousOn.integrableOn_compact
        (show IsCompact (Icc (0:ℝ) t) from isCompact_Icc)).mono_set Ioo_subset_Icc_self)
  · apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro s hs
    apply Tendsto.const_mul
    simp only [ballMean_eq_setAverage _ _ hs.1,setAverage_eq,smul_eq_mul]
    apply Tendsto.const_mul
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B) _ _
      (integrableOn_const measure_closedBall_lt_top.ne)
    · exact ae_restrict_of_ae_restrict_of_subset (hsub hs) hlim
    · exact Eventually.of_forall fun j => (hf j).aestronglyMeasurable
    exact Eventually.of_forall fun j => ae_restrict_of_forall_mem measurableSet_closedBall
      fun y hy => by
        rw [Real.norm_of_nonneg (hb j y (hsub hs hy)).1]
        exact (hb j y (hsub hs hy)).2
  · filter_upwards with j
    exact (continuous_id.mul ((continuous_ballMean (hf j)).comp
      (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  filter_upwards with j
  apply ae_restrict_of_forall_mem measurableSet_Ioo
  intro s hs
  have hi : IntegrableOn (f j) (ball o 2) volume :=
    ((hf j).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have h0 := le_ballMean_of_ae hs.1 (hsub hs) hi
    (ae_restrict_of_forall_mem measurableSet_ball (fun y hy => (hb j y hy).1))
  rw [Real.norm_of_nonneg (mul_nonneg hs.1.le h0)]
  exact mul_le_mul_of_nonneg_left
    (ballMean_le_on_ball hs.1 (hsub hs) hi B (fun y hy => (hb j y (hsub hs hy)).2)) hs.1.le

set_option backward.isDefEq.respectTransparency true in
theorem green_hessian_error {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E → ℝ} {v : ℕ → E → ℝ}
    {r : ℕ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ∀ j, ContDiff ℝ 1 (v j))
    (hr0 : ∀ j, 0 ≤ r j)
    (hb : ∀ j z, ‖fderiv ℝ (v j) z - fderiv ℝ u z‖ ≤ r j)
    (ht : 0 < t) (x : E) :
    ∀ j : ℕ, ‖fderiv ℝ (fderiv ℝ (green (v j) t)) x -
      fderiv ℝ (fderiv ℝ (green u t)) x‖ ≤ (4*((Module.finrank ℝ E:ℝ)+1)/t)*r j := by
  have he (w : E → ℝ) (hw : ContDiff ℝ 1 w) :
      fderiv ℝ (green w t) = G (fderiv ℝ w) t := by
    rw [← G_real hw.continuous ht.le]
    exact funext fun z => (G_deriv (hw.differentiable one_ne_zero)
      (hw.continuous_fderiv one_ne_zero) t z).fderiv
  intro j
  have h1 := (hv j).continuous_fderiv one_ne_zero
  have h2 := hu.continuous_fderiv one_ne_zero
  have hd := G_deriv_bound (h1.sub h2) (hr0 j) (hb j) ht x
  rw [G_sub h1 h2, fderiv_sub ((G_one h1 ht).differentiable one_ne_zero x)
    ((G_one h2 ht).differentiable one_ne_zero x)] at hd
  rw [he _ hu, he _ (hv j)]
  exact hd

private theorem limit_of_error {E : Type*} [NormedAddCommGroup E] (f : ℕ → E) (y : E)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (h : ∀ j, ‖f j - y‖ ≤ r j) :
    Tendsto f atTop (𝓝 y) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hr.eventually (gt_mem_nhds hε)] with j hj
  rw [dist_eq_norm]
  exact (h j).trans_lt hj

/-- Smooth approximation criterion for the mixed trace inequality. The
density roots need only converge almost everywhere under a common bound.
The approximating Hessians need no uniform second derivative estimate. -/
theorem mixed_of_approximation {u g : ComplexModel n → ℝ}
    {v f : ℕ → ComplexModel n → ℝ} {r : ℕ → ℝ} {B : ℝ} (hn : 0 < n)
    (hu : ContDiff ℝ 1 u) (hv : ∀ j, ContDiff ℝ 2 (v j))
    (hr : Tendsto r atTop (𝓝 0)) (hr0 : ∀ j, 0 ≤ r j)
    (hb : ∀ j z, ‖fderiv ℝ (v j) z - fderiv ℝ u z‖ ≤ r j)
    (hf : ∀ j, Continuous (f j))
    (hlim : ∀ᵐ y ∂volume.restrict (ball o 2), Tendsto (fun j => f j y) atTop (𝓝 (g y)))
    (he : ∀ j, ∀ y ∈ ball o 2, (complexHessian (v j) y).PosSemidef ∧
      0 ≤ f j y ∧ f j y ≤ B ∧ f j y ^ n ≤ (complexHessian (v j) y).det.re)
    (ht : 0 < t) (ht1 : t ≤ 1/2) (hx : x ∈ closedBall o 1)
    (M : Herm n) (hm : M.PosDef) (hm1 : M.det = 1) :
    (n:ℝ) * green g t x ≤ (M * averageHessian u t x).trace.re := by
  have hg := green_density_limit hf (fun j y hy => ⟨(he j y hy).2.1,(he j y hy).2.2.1⟩)
    hlim ht ht1 hx
  let A := 4*((Module.finrank ℝ (ComplexModel n):ℝ)+1)/t
  have hlim' : Tendsto (fun j => A*r j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hr.const_mul A
  have hd' := limit_of_error (E := Bilinear n)
    (fun j => fderiv ℝ (fderiv ℝ (green (v j) t)) x)
    (fderiv ℝ (fderiv ℝ (green u t)) x) _ hlim'
    (green_hessian_error hu (fun j => (hv j).of_le (by norm_num)) hr0 hb ht x)
  have hd := ((testTrace M).continuous.tendsto _).comp hd'
  simp only [Function.comp_def,testTrace_eq] at hd
  exact le_of_tendsto_of_tendsto' (hg.const_mul _) hd (fun j =>
    classical_mixed hn (hv j) (hf j)
      (fun y hy => ⟨(he j y hy).1,(he j y hy).2.1,(he j y hy).2.2.2⟩) ht ht1 hx M hm hm1)

theorem AnalyticInput.of_approximation {u w g : ComplexModel n → ℝ}
    {v f : ℕ → ComplexModel n → ℝ} {r : ℕ → ℝ} {B : ℝ} (hn : 0 < n)
    (hu : ContDiff ℝ 1 w) (hw : EqOn u w (closedBall o (7/4)))
    (hv : ∀ j, ContDiff ℝ 2 (v j))
    (hr : Tendsto r atTop (𝓝 0)) (hr0 : ∀ j, 0 ≤ r j)
    (hb : ∀ j z, ‖fderiv ℝ (v j) z - fderiv ℝ w z‖ ≤ r j)
    (hf : ∀ j, Continuous (f j))
    (hlim : ∀ᵐ y ∂volume.restrict (ball o 2), Tendsto (fun j => f j y) atTop (𝓝 (g y)))
    (he : ∀ j, ∀ y ∈ ball o 2, (complexHessian (v j) y).PosSemidef ∧
      0 ≤ f j y ∧ f j y ≤ B ∧ f j y ^ n ≤ (complexHessian (v j) y).det.re)
    (hc : StrictComparison o u (fun z => g z ^ n))
    (hs : ∀ t, 0 < t → t ≤ 1/2 → ∀ z ∈ closedBall o 1,
      sphereMean u t z - u z = t^2 / (n:ℝ) * (averageHessian u t z).trace.re) :
    AnalyticInput o u g := by
  refine ⟨hc,?_,hs⟩
  intro t ht ht1 z hz M hm hm1
  have hc' := green_congr_local hw ht ht1 hz
  have hd : fderiv ℝ (fderiv ℝ (green u t)) z = fderiv ℝ (fderiv ℝ (green w t)) z :=
    hc'.fderiv.fderiv_eq
  have heq : averageHessian u t z = averageHessian w t z := by
    unfold averageHessian
    rw [← complexPart_eq,← complexPart_eq,hd]
  rw [heq]
  exact mixed_of_approximation hn hu hv hr hr0 hb hf hlim he ht ht1 hz M hm hm1

end InteriorCMA
