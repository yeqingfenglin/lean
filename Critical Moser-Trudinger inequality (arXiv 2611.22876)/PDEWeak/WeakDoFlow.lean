import PDEWeak.DoApplication

/-!
# The parabolic solution for a smooth weak mean field representative

For initial data coming from a bounded solution of the elliptic equation,
the shrinking profile satisfies the parabolic problem on the entire slab.
The values of the initial extension outside the closed ball play no role.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

open Filter Metric Set
open scoped ComplexOrder ContDiff Topology
open KEBall KEBall.BedfordTaylor
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian_smul)

noncomputable section
namespace PDEWeak

variable {n : ℕ} {Λ : ℝ} {u : ComplexModel n → ℝ}

/-- The Do solution associated to the original mean field initial data,
including joint smoothness through the initial time. -/
theorem BoundedSolution.do_of_closed_smooth (hn : 0 < n) (h : BoundedSolution Λ u)
    (hs : ∃ w : E n → ℝ, ContDiffOn ℝ ∞ w (closedUnitBall n) ∧ EqOn w 0 (unitSphere n) ∧
      ∀ x ∈ unitBall n, w x = u (complexCoordinates n x))
    {v : ComplexModel n → ℝ} (he : EqOn v u (complexUnitBall n))
    (hz : EqOn v 0 (sphere (0 : ComplexModel n) 1)) :
    DoSolution (coefficient Λ u) v (fun t x => (1-t)*v x) ∧
    DoFlow (coefficient Λ u) (fun t x => (1-t)*v x) ∧
    ContDiffOn ℝ ∞ (Function.uncurry (fun t x => (1-t)*v x)) (doSlab n 0) := by
  obtain ⟨w,hw,hw0,hwe⟩ := hs
  let r := v ∘ complexCoordinates n
  have hr (x : E n) (hx : x ∈ unitBall n) : r x = u (complexCoordinates n x) :=
    he (mem_ball_zero_iff.mpr (((complexCoordinates n).norm_map x).trans_lt
      (mem_ball_zero_iff.mp hx)))
  have hrs : ContDiffOn ℝ ∞ r (closedUnitBall n) := by
    apply hw.congr
    intro x hx
    by_cases hi : x ∈ unitBall n
    · exact (hr x hi).trans (hwe x hi).symm
    · have hb : x ∈ unitSphere n := mem_sphere_zero_iff_norm.mpr
        (le_antisymm (mem_closedBall_zero_iff.mp hx)
          (le_of_not_gt (fun hlt => hi (mem_ball_zero_iff.mpr hlt))))
      have hc : complexCoordinates n x ∈ sphere (0 : ComplexModel n) 1 :=
        mem_sphere_zero_iff_norm.mpr (((complexCoordinates n).norm_map x).trans
          (mem_sphere_zero_iff_norm.mp hb))
      exact (hz hc).trans (hw0 hb).symm
  have hv : ContDiffOn ℝ ∞ v (closedBall (0 : ComplexModel n) 1) := by
    have hm : MapsTo (complexCoordinates n).symm (closedBall (0 : ComplexModel n) 1)
        (closedUnitBall n) := fun z hz =>
      mem_closedBall_zero_iff.mpr (((complexCoordinates n).symm.norm_map z).trans_le
        (mem_closedBall_zero_iff.mp hz))
    have hc : ContDiffOn ℝ ∞ (r ∘ (complexCoordinates n).symm)
        (closedBall (0 : ComplexModel n) 1) :=
      hrs.comp (complexCoordinates n).symm.toContinuousLinearEquiv.contDiff.contDiffOn hm
    simpa only [r, Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using hc
  have hclass := h.classical_of_C2_slice hn
    ((hrs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).mono ball_subset_closedBall) hr
  let V := fun (t : ℝ) (x : ComplexModel n) => (1-t)*v x
  have hV : ContDiffOn ℝ ∞ (Function.uncurry V) (doSlab n 0) :=
    (contDiffOn_const.sub contDiff_fst.contDiffOn).mul
      (hv.comp contDiff_snd.contDiffOn (fun _ hx => hx.2))
  have hflow : DoFlow (coefficient Λ u) V := by
    refine ⟨hV.continuousOn, fun t _ => contDiffOn_const.mul hv, ?_⟩
    intro t ht x hx
    let y := (complexCoordinates n).symm x
    have hy : y ∈ unitBall n := mem_ball_zero_iff.mpr
      (((complexCoordinates n).symm.norm_map x).trans_lt (mem_ball_zero_iff.mp hx))
    have hxy : complexCoordinates n y = x := LinearIsometryEquiv.apply_symm_apply _ _
    have hH : PshLines.FirstPass.MongeAmpere.complexHessian v x = complexHessian r y := by
      have hcoord := complexHessian_coordinates (hrs.contDiffAt
        (show closedUnitBall n ∈ 𝓝 y from closedBall_mem_nhds_of_mem hy))
      rw [hxy] at hcoord
      simpa only [r, Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using hcoord
    have hpos : 0 < 1-t := by linarith [ht.2]
    have hv2 : ContDiffAt ℝ 2 v x :=
      (hv.contDiffAt (closedBall_mem_nhds_of_mem hx)).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
    rw [show V t = (1-t) • v from rfl, complexHessian_smul hv2, hH]
    refine ⟨(hclass y hy).1.smul (show (0 : ℂ) < ↑(1-t) by exact_mod_cast hpos),
      -v x, ?_, ?_⟩
    · simpa [V] using (((hasDerivAt_id' t).const_sub (1:ℝ)).mul_const (v x))
    · rw [Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, (hclass y hy).2,
        show r y = v x by rw [show r y = v (complexCoordinates n y) from rfl, hxy],
        mul_assoc]
  refine ⟨⟨hV.continuousOn, ?_, ?_, hV.mono (prod_mono Ioo_subset_Icc_self Subset.rfl),
    fun t ht => hflow.equation t ⟨ht.1,ht.2.le⟩⟩, hflow, hV⟩
  · intro x _
    simp
  · intro t _ x hx
    simp [hz hx]

end PDEWeak

