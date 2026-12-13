import PDEWeak.BedfordTaylor

/-!
# Semipositivity of upper touching tests

A continuous plurisubharmonic function has the ordinary real circle
submean property on every complex line. A touching test dominates the
boundary values on all sufficiently small circles. The second-order
circle-mean formula thus gives a nonnegative Levi form in each direction.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
open Filter Set Metric MeasureTheory Laplacian TopologicalSpace PshLines
open PshLines.FirstPass (ComplexModel complexHessian_dotProduct_mulVec_eq_leviForm)
open PshLines.FirstPass.MongeAmpere
open scoped Topology ComplexOrder ContDiff

namespace PDEWeak

variable {n : ℕ} {Ω : Opens (ComplexModel n)} {u ψ f : ComplexModel n → ℝ}
    {x : ComplexModel n}

/-- A test touching a continuous PSH function from above has nonnegative
Levi form at the contact point. No determinant information is used. -/
theorem upper_levi (hp : PlurisubharmonicOn (fun z => (u z : EReal)) Ω)
    (hu : ContinuousOn u Ω) (hx : x ∈ Ω)
    (hc : ContDiff ℝ 2 ψ) (he : ψ x = u x) (hle : ∀ᶠ y in 𝓝 x, u y ≤ ψ y)
    (v : ComplexModel n) : 0 ≤ leviForm ψ x v := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hle.and (Ω.isOpen.eventually_mem hx))
  obtain ⟨R,hR,L,_,hL,_,hdiscs⟩ := exists_compact_affineClosedDisc_family
    isCompact_singleton isOpen_ball (singleton_subset_iff.mpr (mem_ball_self hε)) v
  have hd : DiscPshOn (fun y => (u y : EReal)) Ω := hp.discPshOn
  have hmean : ∀ r ∈ Ioo 0 R,
      ψ x ≤ Real.circleAverage (fun ζ : ℂ => ψ (x + ζ • v)) 0 r := by
    intro r hr
    have hsmall : affineClosedDisc x v r ⊆ ball x ε :=
      (hdiscs x (mem_singleton x) r hr.2.le).trans hL
    have hsub : affineClosedDisc x v r ⊆ Ω := fun _ hy => (hball (hsmall hy)).2
    obtain ⟨C,hC⟩ := hd.exists_disc_upper_bound x v hr.1.le hsub
    let path (t : ℝ) := x + circleMap 0 r t • v
    have hpath : Continuous path := by unfold path; fun_prop
    have hdisc (t : ℝ) : path t ∈ affineClosedDisc x v r :=
      circle_mem_affineClosedDisc x v hr.1.le t
    have hi : IntervalIntegrable (fun t => u (path t)) volume 0 (2*Real.pi) :=
      (hu.comp_continuous hpath (fun t => hsub (hdisc t))).intervalIntegrable _ _
    have hj : IntervalIntegrable (fun t => ψ (path t)) volume 0 (2*Real.pi) :=
      (hc.continuous.comp hpath).intervalIntegrable _ _
    have hmeanU : u x ≤ Real.circleAverage (fun ζ : ℂ => u (x + ζ • v)) 0 r :=
      (circleDeficit_coe_le_iff x v r C hi
        (fun t => EReal.coe_le_coe_iff.mp (hC _ (hdisc t)))
        (EReal.coe_le_coe_iff.mp (hC x (center_mem_affineClosedDisc x v hr.1.le)))).mp
        (hd.submean x v r hr.1 hsub C hC)
    rw [he]
    apply hmeanU.trans
    simp only [Real.circleAverage,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by positivity) hi hj
      (fun t _ => (hball (hsmall (hdisc t))).1)) (by positivity)
  have hline : ContDiff ℝ 2 (fun ζ : ℂ => ψ (x + ζ • v)) :=
    hc.comp (contDiff_const.add (complexLineLinear v).contDiff)
  have hlap : 0 ≤ Δ (fun ζ : ℂ => ψ (x + ζ • v)) 0 :=
    laplacian_nonneg_of_circleAverage_submean hline 0 hR (by simpa using hmean)
  simpa using (laplacian_complexLine_nonneg_iff hc x v 0).mp hlap

theorem BTSolution.upper_psd (h : BTSolution Ω u f) (hu : ContinuousOn u Ω)
    (hx : x ∈ Ω) {ψ : ComplexModel n → ℝ} (hc : ContDiff ℝ ∞ ψ)
    (he : ψ x = u x) (hle : ∀ᶠ y in 𝓝 x, u y ≤ ψ y) :
    (complexHessian ψ x).PosSemidef := by
  have hc2 : ContDiff ℝ 2 ψ := hc.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (complexHessian_isHermitian hc2.contDiffAt)
  intro w
  rw [complexHessian_dotProduct_mulVec_eq_leviForm hc2.contDiffAt w]
  exact Complex.nonneg_iff.mpr ⟨upper_levi h.equation.1.1 hu hx hc2 he hle _,rfl⟩

/-- The upper test may be C² only in a neighborhood of the touching point. -/
theorem BTSolution.upper_psd_at (h : BTSolution Ω u f) (hu : ContinuousOn u Ω)
    (hx : x ∈ Ω) {ψ : ComplexModel n → ℝ} (hc : ContDiffAt ℝ 2 ψ x)
    (he : ψ x = u x) (hle : ∀ᶠ y in 𝓝 x, u y ≤ ψ y) :
    (complexHessian ψ x).PosSemidef := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hc.eventually (by norm_num))
  let φ : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  let v (y : ComplexModel n) := φ y * ψ y
  have hv : ContDiff ℝ 2 v := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ ball x r
    · exact φ.contDiff.contDiffAt.mul (hs hy)
    have hy' : φ.rOut < dist y x := by
      change r/2 < dist y x
      rw [mem_ball,not_lt] at hy
      linarith
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [((continuous_id.dist continuous_const).tendsto y).eventually
      (lt_mem_nhds hy')] with z hz
    change φ.rOut < dist z x at hz
    unfold v
    rw [φ.zero_of_le_dist hz.le,zero_mul]
  have hvp : v =ᶠ[𝓝 x] ψ := by
    filter_upwards [closedBall_mem_nhds x (by positivity : 0 < r/4)] with y hy
    unfold v
    rw [φ.one_of_mem_closedBall hy,one_mul]
  have hvx := hvp.eq_of_nhds.trans he
  have hl : ∀ᶠ y in 𝓝 x, u y ≤ v y := by
    filter_upwards [hvp,hle] with y hy hy'
    exact hy.symm ▸ hy'
  have hh : complexHessian v x = complexHessian ψ x := by
    rw [← InteriorCMA.complexPart_eq,← InteriorCMA.complexPart_eq,hvp.fderiv.fderiv_eq]
  rw [← hh]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (complexHessian_isHermitian hv.contDiffAt)
  intro w
  rw [complexHessian_dotProduct_mulVec_eq_leviForm hv.contDiffAt w]
  exact Complex.nonneg_iff.mpr ⟨upper_levi h.equation.1.1 hu hx hv hvx hl _,rfl⟩

end PDEWeak
