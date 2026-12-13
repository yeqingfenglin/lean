import PDEWeak.FixedComparison
import PDEWeak.DoInitial
import KEBall.DirichletPrescribedDensitySolvable

/-! # Smooth reference problems with a fixed denominator

The input of the Dirichlet problem need not have zero trace. We keep the
partition function of the target fixed during this first approximation.
The construction of the global smooth extension of the output follows
KEBall.MoserTrudingerSmoothGibbsExtension. -/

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

def frozen (γ Z : ℝ) (q : E n → ℝ) (x : E n) : ℝ := Real.exp (-γ * q x) / Z

theorem solve_frozen (hn : 2 ≤ n) {Z : ℝ} (hZ : 0 < Z) (γ : ℝ)
    (hq : ContDiff ℝ ∞ q) :
    ∃ v : E n → ℝ, SmoothBall v ∧
      ∀ x ∈ unitBall n, (complexHessian v x).det.re = frozen γ Z q x := by
  have hf : ContDiff ℝ ∞ (frozen γ Z q) := ((contDiff_const.mul hq).exp).div_const _
  obtain ⟨p,hs,hz,hp,hd⟩ := exists_smoothNear_dirichlet_prescribed_density hn hf
    (fun _ _ => div_pos (Real.exp_pos _) hZ)
  obtain ⟨v,hv,he⟩ := exists_global_contDiff_of_smoothNear hs
  have hH (x : E n) (hx : x ∈ unitBall n) : complexHessian v x = complexHessian p x :=
    complexHessian_congr_of_eventuallyEq (he x (ball_subset_closedBall hx))
  refine ⟨v,⟨hv,fun x hx => (he x (sphere_subset_closedBall hx)).self_of_nhds.trans (hz x hx),
    fun x hx => hH x hx ▸ hp x hx⟩,?_⟩
  intro x hx
  rw [hH x hx,hd x hx]

theorem FixedDatum.reference (hn : 2 ≤ n) (hw : FixedDatum γ w)
    {B δ : ℝ} (hb : ∀ x ∈ closedUnitBall n, |w x| ≤ B) (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ s p : E n → ℝ, ContDiff ℝ ∞ s ∧ SmoothBall p ∧
      (∀ x ∈ unitBall n, (complexHessian p x).det.re = frozen γ (normalizingIntegral γ w) s x) ∧
      (∀ x ∈ closedUnitBall n, |s x - w x| ≤ δ) ∧
      ∀ x ∈ closedUnitBall n, |p x - w x| ≤ 2*B*δ := by
  have hn0 : 0 < n := by omega
  have hγ := hw.pos
  let e := complexCoordinates n
  have hz : EqOn (w ∘ e.symm) 0 (sphere (0 : ComplexModel n) 1) :=
    fun z hz => hw.zero _ (mem_sphere_zero_iff_norm.mpr
      ((e.symm.norm_map z).trans (mem_sphere_zero_iff_norm.mp hz)))
  obtain ⟨r,hr,_,_,ht⟩ := do_initial_approx_collar (hw.cont.comp e.symm.continuous) hw.psh hz
  obtain ⟨j,hj⟩ := (Metric.tendstoUniformlyOn_iff.mp ht (δ / (γ+1)) (by positivity)).exists
  let s := r j ∘ e
  have hs : ContDiff ℝ ∞ s := (hr j).comp e.toContinuousLinearEquiv.contDiff
  have hsw (x : E n) (hx : x ∈ closedUnitBall n) : |s x - w x| * (γ+1) < δ := by
    have ht' := hj (e x) (mem_closedBall_zero_iff.mpr
      ((e.norm_map x).trans_le (mem_closedBall_zero_iff.mp hx)))
    apply (lt_div_iff₀ (by positivity : 0 < γ+1)).mp
    simpa only [s, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply, Real.dist_eq,
      abs_sub_comm (w x)] using ht'
  have hZ := normalizingIntegral_pos_of_continuousOn hn0 hw.cont.continuousOn γ
  obtain ⟨p,hp,he⟩ := solve_frozen hn hZ γ hs
  refine ⟨s,p,hs,hp,he,fun x hx => ?_,hw.compare hn0 hp hb hd hd' ?_⟩
  · nlinarith only [hsw x hx,mul_nonneg (abs_nonneg (s x-w x)) hγ.le]
  intro x hx
  have h := hsw x (ball_subset_closedBall hx)
  have h1 := mul_le_mul_of_nonneg_left (le_abs_self (s x - w x)) hγ.le
  have h2 := mul_le_mul_of_nonneg_left (neg_le_abs (s x - w x)) hγ.le
  rw [he x hx,frozen,gibbsDensity,← mul_div_assoc,← mul_div_assoc,← Real.exp_add,← Real.exp_add,
    div_lt_div_iff_of_pos_right hZ,div_lt_div_iff_of_pos_right hZ,
    Real.exp_lt_exp,Real.exp_lt_exp]
  constructor <;> linarith only [h,h1,h2,abs_nonneg (s x-w x)]

end PDEWeak
