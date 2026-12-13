import PDEWeak.Parabolic
import PDEWeak.DoSliceSmooth
import KEBall.MoserTrudingerGibbsDensityBounds

/-! # Quantitative elliptic comparison at a continuous fixed point

We multiply the weak solution by two scalar factors and use the smooth
competitor as a spatial test. In particular no derivative of the fixed
point is used, and no subcritical restriction on the parameter occurs. -/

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

structure SmoothBall (v : E n → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ v
  zero : ∀ x ∈ unitSphere n, v x = 0
  pos : ∀ x ∈ unitBall n, (complexHessian v x).PosDef

structure FixedDatum (γ : ℝ) (w : E n → ℝ) : Prop where
  pos : 0 < γ
  cont : Continuous w
  zero : ∀ x ∈ unitSphere n, w x = 0
  psh : PshLines.FirstPass.MongeAmpere.IsLocallyBoundedPshOn
    (⊤ : Opens (ComplexModel n)) (w ∘ (complexCoordinates n).symm)
  bt : BTSolution (complexUnitBall n) (w ∘ (complexCoordinates n).symm)
    (gibbsDensity γ w ∘ (complexCoordinates n).symm)

private theorem no_strict_maximum {F : ComplexModel n → ℝ} (h : Continuous F)
    (hz : ∀ z ∈ sphere (0 : ComplexModel n) 1, F z = 0)
    (hi : ∀ z ∈ complexUnitBall n, ¬ IsLocalMax F z) :
    ∀ z ∈ closedBall (0 : ComplexModel n) 1, F z ≤ 0 := by
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall (0 : ComplexModel n) 1).exists_isMaxOn
    ⟨0,mem_closedBall_self (by norm_num)⟩ h.continuousOn
  intro z hz'
  refine (hm hz').trans ?_
  rcases (mem_closedBall_zero_iff.mp hx).lt_or_eq with hl|he
  · have hb : x ∈ complexUnitBall n := mem_ball_zero_iff.mpr hl
    exact (hi x hb (hm.isLocalMax (mem_of_superset
      ((complexUnitBall n).isOpen.mem_nhds hb) ball_subset_closedBall))).elim
  · exact (hz x (mem_sphere_zero_iff_norm.mpr he)).le

theorem FixedDatum.compare (hn : 0 < n) (hw : FixedDatum γ w) (hv : SmoothBall v)
    {B ε : ℝ} (hb : ∀ x ∈ closedUnitBall n, |w x| ≤ B)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hd : ∀ x ∈ unitBall n,
      Real.exp (-ε) * gibbsDensity γ w x < (complexHessian v x).det.re ∧
      (complexHessian v x).det.re < Real.exp ε * gibbsDensity γ w x) :
    ∀ x ∈ closedUnitBall n, |v x - w x| ≤ 2 * B * ε := by
  let e := complexCoordinates n
  let u := w ∘ e.symm
  let p := v ∘ e.symm
  let f := gibbsDensity γ w ∘ e.symm
  have hu : Continuous u := hw.cont.comp e.symm.continuous
  have hp : ContDiff ℝ ∞ p := hv.smooth.comp e.symm.toContinuousLinearEquiv.contDiff
  have hf : Continuous f :=
    ((Real.continuous_exp.comp (continuous_const.mul hw.cont)).div_const _).comp e.symm.continuous
  have hz (z : ComplexModel n) (hz : z ∈ sphere (0 : ComplexModel n) 1) :
      u z = 0 ∧ p z = 0 := by
    have hy : e.symm z ∈ unitSphere n := mem_sphere_zero_iff_norm.mpr
      ((e.symm.norm_map z).trans (mem_sphere_zero_iff_norm.mp hz))
    exact ⟨hw.zero _ hy,hv.zero _ hy⟩
  have htest (z : ComplexModel n) (hz : z ∈ complexUnitBall n) :
      (PshLines.FirstPass.MongeAmpere.complexHessian p z).PosDef ∧
      Real.exp (-ε) ^ n * f z <
        (PshLines.FirstPass.MongeAmpere.complexHessian p z).det.re ∧
      (PshLines.FirstPass.MongeAmpere.complexHessian p z).det.re < Real.exp ε ^ n * f z := by
    have hy : e.symm z ∈ unitBall n := mem_ball_zero_iff.mpr
      ((e.symm.norm_map z).trans_lt (mem_ball_zero_iff.mp hz))
    have hH : PshLines.FirstPass.MongeAmpere.complexHessian p z =
        complexHessian v (e.symm z) := by
      simpa only [e,LinearIsometryEquiv.apply_symm_apply] using
        (complexHessian_coordinates (x := e.symm z) hv.smooth.contDiffAt)
    have hfp : 0 < f z := div_pos (Real.exp_pos _)
      (normalizingIntegral_pos_of_continuousOn hn hw.cont.continuousOn γ)
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [hH, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    refine ⟨hv.pos _ hy, lt_of_le_of_lt ?_ (hd _ hy).1, lt_of_lt_of_le (hd _ hy).2 ?_⟩
    · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hfp.le
    · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hfp.le
  have hp2 : ContDiff ℝ 2 p := hp.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hlow := no_strict_maximum (F := fun z => Real.exp ε * u z - p z)
    ((continuous_const.mul hu).sub hp.continuous)
    (fun z h => by rw [(hz z h).1,(hz z h).2,mul_zero,sub_zero]) (by
      intro z h hm
      exact (htest z h).2.2.not_ge ((hw.bt.const_mul (Real.exp_pos ε)).det_at_max hn
        (continuous_const.mul hu).continuousOn h (continuous_const.mul hf).continuousAt
        hp2.contDiffAt (htest z h).1 hm))
  have hhigh := no_strict_maximum (F := fun z => p z - Real.exp (-ε) * u z)
    (hp.continuous.sub (continuous_const.mul hu))
    (fun z h => by rw [(hz z h).1,(hz z h).2,mul_zero,sub_zero]) (by
      intro z h hm
      exact (htest z h).2.1.not_ge ((hw.bt.const_mul (Real.exp_pos (-ε))).det_at_min hn
        (continuous_const.mul hu).continuousOn h (continuous_const.mul hf).continuousAt
        hp2.contDiffAt (htest z h).1 hm))
  intro x hx
  have hz' : e x ∈ closedBall (0 : ComplexModel n) 1 :=
    mem_closedBall_zero_iff.mpr ((e.norm_map x).trans_le (mem_closedBall_zero_iff.mp hx))
  have hl := hlow _ hz'
  have hh := hhigh _ hz'
  simp only [u,p,Function.comp_apply,LinearIsometryEquiv.symm_apply_apply] at hl hh
  have hmul (d : ℝ) (hd : |d| = ε) : |(Real.exp d - 1) * w x| ≤ 2 * ε * B := by
    rw [abs_mul]
    exact mul_le_mul ((Real.abs_exp_sub_one_le (hd.trans_le he')).trans_eq
      (congrArg (2 * ·) hd)) (hb _ hx) (abs_nonneg _) (by positivity)
  rw [abs_le]
  constructor
  · linarith only [hl,(abs_le.mp (hmul ε (abs_of_pos he))).1]
  · linarith only [hh,(abs_le.mp (hmul (-ε) (by rw [abs_neg,abs_of_pos he]))).2]


theorem SmoothBall.nonpos (hn : 0 < n) (hv : SmoothBall v) :
    ∀ x ∈ closedUnitBall n, v x ≤ 0 := by
  have hE := isE0_onBall_of_smooth_real_model
    (⟨univ,isOpen_univ,subset_univ _,hv.smooth.contDiffOn⟩ : SmoothNear (closedUnitBall n) v)
    (fun y hy => (hv.pos y hy).posSemidef) hv.zero
  intro x hx
  rcases (mem_closedBall_zero_iff.mp hx).lt_or_eq with h|h
  · have hxB : complexCoordinates n x ∈ complexUnitBall n :=
      mem_ball_zero_iff.mpr (((complexCoordinates n).norm_map x).trans_lt h)
    have ha := hE.nonpositive_unitBall hn (complexCoordinates n x) hxB
    change v ((complexCoordinates n).symm (complexCoordinates n x)) ≤ 0 at ha
    simpa only [LinearIsometryEquiv.symm_apply_apply] using ha
  · exact (hv.zero _ (mem_sphere_zero_iff_norm.mpr h)).le

end PDEWeak
