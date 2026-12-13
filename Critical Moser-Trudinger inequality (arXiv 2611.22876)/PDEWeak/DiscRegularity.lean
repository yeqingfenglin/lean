import PDEWeak.DiscComparison
import PDEWeak.DiscExp
import PDEWeak.DiscInterior
import PDEWeak.DiscAngular
import PDEWeak.DiscClosedTwo
import PDEWeak.FixedNormalization

/-! # The normalized equation on the disc

A first sequence of polynomial Poisson solutions recovers one derivative.
A second sequence approximates the exponential source in C¹. Its angular
derivatives solve a signed Poisson equation, giving the boundary data
needed to recover the complete Hessian. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal NNReal Topology
open KEBall KEBall.BedfordTaylor KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak

open scoped Laplacian
open KEBall.BrezisMerle KEBall.DiscPolynomial
variable {γ : ℝ} {w : E 1 → ℝ}

theorem FixedDatum.disc_two (hw : FixedDatum γ w) :
    ContDiffOn ℝ 2 w (closedUnitBall 1) ∧
      ∃ α : ℝ≥0, 0 < α ∧ α < 1 ∧ ∀ x ∈ unitBall 1, HasDirichletHolderAt 2 α w x := by
  obtain ⟨hw1,p,hp,hD⟩ := hw.disc_polynomials
  let c := 4 / normalizingIntegral γ w
  let f (x : E 1) := c * Real.exp (-γ*w x)
  have hf : ContDiffOn ℝ 1 f (closedUnitBall 1) :=
    contDiffOn_const.mul (contDiffOn_const.mul hw1).exp
  have he : f = (fun x => 4*gibbsDensity γ w x) := by
    funext x
    unfold f c gibbsDensity
    ring
  obtain ⟨u,hu,hz,hl,hd⟩ := disc_exp_approx hw1 hp hD c γ
  change TendstoUniformlyOn (fun j => Δ (u j)) f atTop (closedUnitBall 1) at hl
  let F := fderivWithin ℝ f (closedUnitBall 1)
  change TendstoUniformlyOn (fun j => fderiv ℝ (Δ (u j))) F atTop (closedUnitBall 1) at hd
  have hU := hw.disc_converges hu hz (he ▸ hl)
  have hdu := (disc_one hu hz hw.cont.continuousOn hf.continuousOn hU hl).2
  have hs : UniqueDiffOn ℝ (closedUnitBall 1) :=
    uniqueDiffOn_convex (convex_closedBall (0 : E 1) 1)
      ⟨0, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ zero_lt_one)⟩
  have hF : ContinuousOn F (closedUnitBall 1) := hf.continuousOn_fderivWithin hs le_rfl
  have ha := disc_angular hu hz hw1 hF hdu hd
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : E 1) 1).exists_bound_of_continuousOn hF
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hd 1 zero_lt_one)
  let ι := fun j : ℕ => j + N
  have ht : Tendsto ι atTop atTop := tendsto_atTop_mono (fun j => Nat.le_add_right j N) tendsto_id
  obtain ⟨hi,hh⟩ := PDEWeak.disc_two (fun j => hu (ι j)) (fun j => hz (ι j))
    hw.cont.continuousOn hf.continuousOn (hU.seq_tendstoUniformlyOn ι ht)
    (hl.seq_tendstoUniformlyOn ι ht) (by positivity : 0 ≤ |B|+1) (by
      intro j x hx
      have hc := ball_subset_closedBall hx
      have h := hN (ι j) (Nat.le_add_left N j) x hc
      rw [dist_comm,dist_eq_norm] at h
      linarith only [norm_le_norm_sub_add (fderiv ℝ (Δ (u (ι j))) x) (F x),h,hB x hc,le_abs_self B])
  refine ⟨disc_closed_two hw1 hi hf.continuousOn ?_ ha,hh⟩
  intro x hx
  rw [he]
  change Δ w x = 4*gibbsDensity γ w x
  rw [← hw.classical (by decide) hi x hx,Matrix.det_fin_one,
    complexHessian_real_entry_C2 (hi.contDiffAt (isOpen_ball.mem_nhds hx)),
    laplacian_eq_realHessian_disc]
  norm_num [Complex.mul_re,Complex.inv_re,Complex.inv_im]
  ring

end PDEWeak
