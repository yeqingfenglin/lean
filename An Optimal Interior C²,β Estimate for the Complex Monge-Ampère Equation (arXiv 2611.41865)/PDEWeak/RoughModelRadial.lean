import PDEWeak.RoughModelRadialFirst

/-! # Real and complex second derivatives of a one-coordinate radial potential -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
open Filter Metric Set Laplacian InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace
open PshLines (realHessian_eq_fderiv)
open PshLines.FirstPass.MongeAmpere (complexHessian coordinateVector)
noncomputable section
namespace PDEWeak.RoughModel

variable {F : ℝ → ℝ} {ε : ℝ} {z : Space}

theorem radial_second (h : ContDiffAt ℝ 2 F (radial z + ε)) (a b : Space) :
    fderiv ℝ (fderiv ℝ (fun y : Space => F (radial y + ε))) z a b =
      2 * deriv F (radial z + ε) * ⟪a 0, b 0⟫ +
      4 * deriv (deriv F) (radial z + ε) * ⟪z 0, a 0⟫ * ⟪z 0, b 0⟫ := by
  let U (y : Space) := F (radial y + ε)
  have hq : ContDiff ℝ 2 (fun y : Space => radial y + ε) :=
    (contDiff_infty.mp radial_smooth 2).add contDiff_const
  have hU : ContDiffAt ℝ 2 U z := h.comp z hq.contDiffAt
  have hc := (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd : HasFDerivAt (fun y => fderiv ℝ U y b) ((fderiv ℝ (fderiv ℝ U) z).flip b) z := by
    simpa using hc.hasFDerivAt.clm_apply (hasFDerivAt_const b z)
  let L := (innerSL ℝ (b 0)).comp
    ((EuclideanSpace.proj (0 : Fin 2) : Space →L[ℂ] ℂ).restrictScalars ℝ)
  have hL (y : Space) : L y = ⟪y 0, b 0⟫ := by
    change ⟪b 0, y 0⟫ = ⟪y 0, b 0⟫
    exact real_inner_comm _ _
  have he : (fun y => fderiv ℝ U y b) =ᶠ[𝓝 z] fun y => 2 * deriv F (radial y + ε) * L y := by
    filter_upwards [(hq.continuous.tendsto z).eventually (h.eventually (by norm_num))] with y hy
    rw [hL]
    exact radial_first (ε := ε) (z := y) (hy.differentiableAt (by norm_num)) b
  have h' : DifferentiableAt ℝ (deriv F) (radial z + ε) :=
    (h.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hs := (radial_smooth.differentiable (by simp) z).hasFDerivAt.add_const ε
  have hm := ((h'.hasDerivAt.comp_hasFDerivAt z hs).const_mul 2).mul (L.hasFDerivAt (x := z))
  change ((fderiv ℝ (fderiv ℝ U) z).flip b) a = _
  rw [← hd.fderiv,he.fderiv_eq]
  change fderiv ℝ ((fun y => 2 * (deriv F ∘ fun y => radial y + ε) y) * ⇑L) z a = _
  rw [hm.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,Function.comp_apply,hL,radial_fderiv]
  ring

private theorem inner_coords (x y : ℂ) : ⟪x,y⟫ = x.re*y.re+x.im*y.im := by
  rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply']
  change ((starRingEnd ℂ) x * y).re = _
  simp [Complex.mul_re]

private theorem radial_sq (z : Space) :
    radial z = (z 0).re * (z 0).re + (z 0).im * (z 0).im := by
  rw [radial,← real_inner_self_eq_norm_sq,inner_coords]

theorem radial_hessian (h : ContDiffAt ℝ 2 F (radial z + ε)) :
    complexHessian (fun y : Space => F (radial y + ε)) z =
      Matrix.diagonal (fun i : Fin 2 => if i = 0 then
        ((deriv F (radial z + ε) + radial z * deriv (deriv F) (radial z + ε) : ℝ) : ℂ)
        else 0) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp only [complexHessian,realHessian_eq_fderiv,radial_second h] <;>
    simp [coordinateVector,PiLp.smul_apply,radial_sq]
  ring

/-- Localize the trace identity by multiplying by a bump equal to one near the point. -/
theorem laplacian_trace_at {f : Space → ℝ} (hf : ContDiffAt ℝ 2 f z) :
    Δ f z = 4 * (complexHessian f z).trace.re := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hf.eventually (by norm_num))
  let φ : ContDiffBump z := ⟨r/4,r/2,by positivity,by linarith⟩
  let v (y : Space) := φ y * f y
  have hv : ContDiff ℝ 2 v := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ ball z r
    · exact φ.contDiff.contDiffAt.mul (hs hy)
    have hy' : φ.rOut < dist y z := by
      change r/2 < dist y z
      rw [mem_ball,not_lt] at hy
      linarith
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [((continuous_id.dist continuous_const).tendsto y).eventually
      (lt_mem_nhds hy')] with w hw
    change φ.rOut < dist w z at hw
    unfold v
    rw [φ.zero_of_le_dist hw.le,zero_mul]
  have he : v =ᶠ[𝓝 z] f := by
    filter_upwards [closedBall_mem_nhds z (by positivity : 0 < r/4)] with y hy
    unfold v
    rw [φ.one_of_mem_closedBall hy,one_mul]
  have hh : complexHessian v z = complexHessian f z := by
    ext i j : 1
    simp only [complexHessian,realHessian_eq_fderiv,he.fderiv.fderiv_eq]
  rw [← (InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds,InteriorCMA.laplacian_trace hv,hh]

theorem radial_laplacian (h : ContDiffAt ℝ 2 F (radial z + ε)) :
    Δ (fun y : Space => F (radial y + ε)) z =
      4 * (deriv F (radial z + ε) + radial z * deriv (deriv F) (radial z + ε)) := by
  have hu : ContDiffAt ℝ 2 (fun y : Space => F (radial y + ε)) z :=
    h.comp z (((contDiff_infty.mp radial_smooth 2).add contDiff_const).contDiffAt)
  rw [laplacian_trace_at hu,radial_hessian h]
  simp [Matrix.trace]

end PDEWeak.RoughModel
