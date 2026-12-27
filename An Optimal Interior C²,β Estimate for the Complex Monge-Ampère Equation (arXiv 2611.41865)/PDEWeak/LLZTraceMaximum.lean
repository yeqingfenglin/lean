import PDEWeak.LLZTraceMatrix

/-!
# Local trace bound with a small multiple of a larger-scale bound

At the maximum of the trace plus a multiple of the comparison error,
a quadratic penalty in the distance to the centre prevents a boundary
maximum unless the estimate already follows. The smallest eigenvalue
of the comparison metric controls the inverse trace at the contact.
-/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
open Filter Set Metric InteriorCMA
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
open scoped Topology ComplexOrder ContDiff
noncomputable section
namespace PDEWeak.Trace
variable {n : ℕ} {b κ d ε U M t : ℝ}
local notation "X" => ComplexModel n
variable {v w : ComplexModel n → ℝ} {p x : ComplexModel n}

theorem trace_real_bound (v : X → ℝ) (x : X) :
    T v x ≤ (n:ℝ) * ‖fderiv ℝ (fderiv ℝ v) x‖ := by
  let H := fderiv ℝ (fderiv ℝ v) x
  have hb (z : X) (hz : ‖z‖ = 1) : PshLines.realHessian v x z z ≤ ‖H‖ := by
    have h := ((H z).le_opNorm z).trans (mul_le_mul_of_nonneg_right (H.le_opNorm z) (norm_nonneg _))
    rw [hz,mul_one,mul_one,Real.norm_eq_abs] at h
    rw [PshLines.realHessian_eq_fderiv]
    exact (le_abs_self _).trans h
  unfold T
  rw [Matrix.trace,Complex.re_sum]
  refine (Finset.sum_le_sum (g := fun _ => ‖H‖) ?_).trans_eq (by simp [H])
  intro i _
  rw [Matrix.diag_apply,complexHessian_diagonal_re,PshLines.leviForm]
  have hz : ‖coordinateVector i‖ = 1 :=
    (show Orthonormal ℂ (coordinateVector (n := n)) from EuclideanSpace.orthonormal_single).1 i
  have hi : ‖Complex.I • coordinateVector i‖ = 1 := by simp [norm_smul,hz]
  linarith [hb _ hz,hb _ hi,norm_nonneg H]

private theorem hessian_smul_real {u : X → ℝ} (hu : ContDiffAt ℝ 2 u x) (c : ℝ) :
    complexHessian (c • u) x = c • complexHessian u x := by
  rw [complexHessian_smul hu]
  rfl

private theorem inverse_at_contact
    (hv : ContDiff ℝ ∞ v)
    (he : ∀ x ∈ ball (0:X) (1/4), (complexHessian v x).PosDef ∧
      (complexHessian v x).det.re = b)
    (hx : x ∈ ball (0:X) (1/4)) (hw : ContDiffAt ℝ 2 w x)
    (hf : (complexHessian w x - κ • (1:Herm n)).PosSemidef)
    (hκ : 0 < κ) (ht : 0 < t)
    (hmin : IsLocalMin (fun z => (t • v) z - tilt (T v + t • w) p (t*κ/2) 0 z) x) :
    ((complexHessian v x)⁻¹).trace.re ≤ 2*(n:ℝ)/κ := by
  have hv2 := (hv.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffAt (x := x)
  have ht2 := ((smooth_T hv).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffAt
    (x := x)
  have htw : ContDiffAt ℝ 2 (t • w) x := hw.const_smul t
  have htv : ContDiffAt ℝ 2 (t • v) x := hv2.const_smul t
  have hs : ContDiffAt ℝ 2 (T v + t • w) x := ht2.add htw
  have hi := tilt_hessian hs p (t*κ/2) 0
  have hh := hessian_comparison htv hi.1 hmin
  rw [hi.2,complexHessian_add ht2 htw,hessian_smul_real hv2,hessian_smul_real hw] at hh
  have hpd := (he x hx).1
  have htrace := product_nonneg hpd.inv.posSemidef hh
  rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_smul,Matrix.mul_one,Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit)] at htrace
  simp only [Matrix.trace_sub,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,
    Fintype.card_fin,Complex.sub_re,Complex.add_re,Complex.smul_re,smul_eq_mul,
    Complex.natCast_re] at htrace
  have hlow := mul_le_mul_of_nonneg_left (product_floor hpd.inv.posSemidef hf) ht.le
  have hlin := linear_trace hv he hx
  rw [le_div_iff₀ hκ]
  apply le_of_mul_le_mul_left _ ht
  linarith only [htrace,hlow,hlin]

theorem local_trace
    (hv : ContDiff ℝ ∞ v)
    (he : ∀ x ∈ ball (0:X) (1/4), (complexHessian v x).PosDef ∧
      (complexHessian v x).det.re = b)
    (hw : ContDiffOn ℝ 2 w (ball (0:X) (1/4)))
    (hf : ∀ x ∈ ball (0:X) (1/4), (complexHessian w x - κ • (1:Herm n)).PosSemidef)
    (herr : ∀ x ∈ ball (0:X) (1/4), |v x-w x| ≤ ε)
    (hκ : 0 < κ) (hM : 0 < M) (hb : b ≤ M) (hd : 0 < d) (hU : 0 < U)
    (hsub : closedBall p d ⊆ ball (0:X) (1/4))
    (hsup : ∀ z ∈ closedBall p d, T v z ≤ U) :
    T v p ≤ (n:ℝ)*M*(max 1 (2*(n:ℝ)/κ))^n + 8*ε/(κ*d^2)*U := by
  let t := 4*U/(κ*d^2)
  have ht : 0 < t := by unfold t; positivity
  let J := tilt (T v + t • w) p (t*κ/2) 0
  have hcont : ContinuousOn (fun z => J z - (t • v) z) (closedBall p d) := by
    have hw' := hw.continuousOn.mono hsub
    have hv' := hv.continuous
    have hT := (smooth_T hv).continuous
    simp only [J,tilt,Pi.add_apply,Pi.smul_apply]
    fun_prop
  have hp : p ∈ closedBall p d := mem_closedBall_self hd.le
  obtain ⟨x,hx,hmax⟩ := (isCompact_closedBall p d).exists_isMaxOn ⟨p,hp⟩ hcont
  have hpx : J p - (t • v) p ≤ J x - (t • v) x := hmax hp
  simp only [J,tilt,dist_self,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hpx
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (herr p (hsub hp))).2 ht.le
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (herr x (hsub hx))).1 ht.le
  have hsum : T v p ≤ T v x - (t*κ/2)*dist x p^2 + 8*ε/(κ*d^2)*U := by
    rw [show 8*ε/(κ*d^2)*U = 2*t*ε by unfold t; ring]
    linarith only [h1,h2,hpx]
  rcases lt_or_eq_of_le (mem_closedBall.mp hx) with hxi | hxe
  · have hmin : IsLocalMin (fun z => (t • v) z - J z) x := by
      filter_upwards [isOpen_ball.eventually_mem (mem_ball.mpr hxi)] with z hz
      have hle : J z - (t • v) z ≤ J x - (t • v) x := hmax (ball_subset_closedBall hz)
      linarith
    have ht' := inverse_at_contact hv he (hsub hx)
      (hw.contDiffAt (isOpen_ball.mem_nhds (hsub hx))) (hf _ (hsub hx)) hκ ht hmin
    have hp' := he x (hsub hx)
    have hb' := trace_of_inv hp'.1 hM (le_max_left _ _) (hp'.2.le.trans hb)
      (ht'.trans (le_max_right _ _))
    exact hsum.trans (add_le_add_left ((sub_le_self _ (by positivity)).trans hb') _)
  rw [hxe,show t*κ/2*d^2 = 2*U by unfold t; field_simp; norm_num] at hsum
  have hc : 0 ≤ (n:ℝ)*M*(max 1 (2*(n:ℝ)/κ))^n := by positivity
  linarith only [hsum,hsup x hx,hU,hc]

end PDEWeak.Trace
