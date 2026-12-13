import PDEWeak.FixedComparison

/-! # Normalizing the Bedford–Taylor equation

The positive root is chosen from the coefficient and the actual
partition function. No mass threshold enters this change of variables. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal NNReal Topology
open KEBall KEBall.BedfordTaylor KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak

variable {n : ℕ} {γ : ℝ} {w v q : E n → ℝ}

theorem BoundedSolution.normalized {Λ : ℝ} {u : ComplexModel n → ℝ}
    (h : BoundedSolution Λ u) (hn : 0 < n) :
    ∃ (γ : ℝ) (w : E n → ℝ), FixedDatum γ w ∧
      ∀ x ∈ unitBall n, γ * w x = u (complexCoordinates n x) := by
  obtain ⟨_,v,_,hv,hp,he,hz,_⟩ := h.exists_global_extension hn
  let e := complexCoordinates n
  let Z := normalizingIntegral 1 (v ∘ e)
  have hZ : 0 < Z := normalizingIntegral_pos_of_continuousOn hn
    (hv.comp e.continuous).continuousOn 1
  have hb := h.coefficient_pos hn
  let γ := (coefficient Λ u * Z)^((n:ℝ)⁻¹)
  have hγ : 0 < γ := Real.rpow_pos_of_pos (mul_pos hb hZ) _
  have hpow : γ^n = coefficient Λ u * Z :=
    Real.rpow_inv_natCast_pow (mul_pos hb hZ).le hn.ne'
  let w (x : E n) := γ⁻¹ * v (e x)
  have hval (x : E n) : γ * w x = v (e x) := mul_inv_cancel_left₀ hγ.ne' _
  have hZ' : normalizingIntegral γ w = Z := by
    unfold Z normalizingIntegral
    apply integral_congr_ae
    filter_upwards with x
    simp only [neg_mul,hval,one_mul,Function.comp_apply]
  have hw : w ∘ e.symm = (fun z => γ⁻¹ * v z) := by
    ext z
    simp [w]
  refine ⟨γ,w,⟨hγ,continuous_const.mul (hv.comp e.continuous),?_,?_,?_⟩,?_⟩
  · intro x hx
    have hmem : e x ∈ sphere (0 : ComplexModel n) 1 := mem_sphere_zero_iff_norm.mpr
      ((e.norm_map x).trans (mem_sphere_zero_iff_norm.mp hx))
    simp only [w,hz hmem,Pi.zero_apply,mul_zero]
  · rw [hw]
    exact locallyBoundedPsh_const_mul hp (inv_pos.mpr hγ)
  · have heq : gibbsDensity γ w ∘ e.symm =
        fun z => (γ⁻¹)^n * (coefficient Λ u * Real.exp (-v z)) := by
      funext z
      simp only [Function.comp_apply,gibbsDensity,hZ',neg_mul,hval,
        LinearIsometryEquiv.apply_symm_apply,inv_pow,hpow]
      field_simp
    rw [hw,heq]
    exact (h.toBT_of_eqOn hn hv.continuousOn he).const_mul (inv_pos.mpr hγ)
  · intro x hx
    exact (hval _).trans (he (mem_ball_zero_iff.mpr
      ((e.norm_map x).trans_lt (mem_ball_zero_iff.mp hx))))

theorem FixedDatum.classical (hn : 0 < n) (hw : FixedDatum γ w)
    (hs : ContDiffOn ℝ 2 w (unitBall n)) (x : E n) (hx : x ∈ unitBall n) :
    (complexHessian w x).det.re = gibbsDensity γ w x := by
  let e := complexCoordinates n
  let z := e x
  let p := w ∘ e.symm
  let f := gibbsDensity γ w ∘ e.symm
  have hz : z ∈ complexUnitBall n :=
    mem_ball_zero_iff.mpr ((e.norm_map x).trans_lt (mem_ball_zero_iff.mp hx))
  have hu : Continuous p := hw.cont.comp e.symm.continuous
  have hf : Continuous f :=
    ((Real.continuous_exp.comp (continuous_const.mul hw.cont)).div_const _).comp e.symm.continuous
  have hv : ContDiffAt ℝ 2 w x := hs.contDiffAt (isOpen_ball.mem_nhds hx)
  have hp : ContDiffAt ℝ 2 p z := by
    apply ContDiffAt.comp z _ e.symm.toContinuousLinearEquiv.contDiff.contDiffAt
    change ContDiffAt ℝ 2 w (e.symm (e x))
    rwa [LinearIsometryEquiv.symm_apply_apply]
  have hH : PshLines.FirstPass.MongeAmpere.complexHessian p z = complexHessian w x :=
    complexHessian_coordinates_two hv
  have he : f z = gibbsDensity γ w x := by simp [f,z]
  rw [← hH,← he]
  have ht : ∀ᶠ y in 𝓝 z, p y ≤ p y := Eventually.of_forall (fun _ => le_rfl)
  have hpsd := hw.bt.upper_psd_at hu.continuousOn hz hp rfl ht
  have hl := hw.bt.upper_det hn hu.continuousOn hz hf.continuousAt.lowerSemicontinuousAt
    hp hpsd rfl ht
  have hpos : 0 < f z := div_pos (Real.exp_pos _)
    (normalizingIntegral_pos_of_continuousOn hn hw.cont.continuousOn γ)
  have hpd := hpsd.posDef_iff_det_ne_zero.mpr (by
    intro hzero
    have hh := hpos.trans_le hl
    rw [hzero,Complex.zero_re] at hh
    exact lt_irrefl _ hh)
  exact le_antisymm (hw.bt.lower_det hn hu.continuousOn hz
    hf.continuousAt.upperSemicontinuousAt hp hpd rfl ht) hl

end PDEWeak
