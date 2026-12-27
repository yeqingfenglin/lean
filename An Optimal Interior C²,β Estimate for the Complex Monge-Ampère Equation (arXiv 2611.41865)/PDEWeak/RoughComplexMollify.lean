import PDEWeak.RoughComplexRegularization
import PDEWeak.RoughComplexDifference

/-!
# Smooth approximation of Sobolev test potentials

A bounded weak complex Hessian controls the complex Hessians of the
mollifications even when the full real Hessian is only square integrable.
Their limit is identified using strong L² approximation of the real
derivatives and uniqueness of distributional representatives.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
open Filter Metric Set MeasureTheory PshLines InteriorCMA InteriorCMA.Annuli
open scoped Topology ContDiff ComplexOrder ENNReal Matrix.Norms.Elementwise
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
noncomputable section
namespace PDEWeak.Rough
open RoughPoisson
variable {n : ℕ} {o : ComplexModel n} {u v f ψ : ComplexModel n → ℝ} {r R B t : ℝ}
  {U V : ComplexModel n → Herm n}
local notation "X" => ComplexModel n

/-- The smooth functions, their gradients and complex matrices all
come from the same sequence of mollifications. -/
theorem sobolev_mollification (hw : W2p o R u 2) (hu : Continuous u)
    (hU : WeakComplexHessian o R u U) (hb : MemLp U ⊤ (volume.restrict (ball o R)))
    (hr : 0 < r) (hi : r + 1/32 < R) :
    BoundedLimit o r (fun j => fderiv ℝ (approx u j)) (fderiv ℝ u) ∧
    BoundedLimit o r (fun j => complexHessian (approx u j)) U := by
  have hrR : r < R := by linarith
  constructor
  · let s := (r + (R - 1/32)) / 2
    have hs : r < s := by unfold s; linarith
    have hs' : s + 1/32 < R := by unfold s; linarith
    apply BoundedLimit.uniform ((uniform_gradient_radius hw.regular (hr.trans hs) hs').mono
      (closedBall_subset_ball hs))
    · exact fun j => ((smooth hu j).continuous_fderiv (by simp)).continuousOn
    exact fun z hz => ((hw.regular.contDiffAt (isOpen_ball.mem_nhds
      (closedBall_subset_ball hrR hz))).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨V,hV,hv⟩ := complex_approximation hw hu hi.le
  obtain ⟨B,_,hh⟩ := hU.approx_bounded hu hb hi
  have h : BoundedLimit o r (fun j => complexHessian (approx u j)) V := by
    refine ⟨fun j z _ => (hessian_continuous_at (two hu j).contDiffAt).continuousWithinAt,
      ⟨closedBall 0 B,isCompact_closedBall _ _,?_⟩,hv⟩
    filter_upwards with j z hz using mem_closedBall_zero_iff.mpr (hh j z hz)
  have : IsFiniteMeasure (volume.restrict (ball o r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi' := hb.mono_measure (Measure.restrict_mono (ball_subset_ball hrR.le) le_rfl)
  have he := hV.unique (hU.restrict hrR.le) (h.memLp 2) (hi'.mono_exponent le_top)
  refine ⟨h.cont,h.bounded,?_⟩
  filter_upwards [hv,he] with z hz heq
  rwa [← heq]

theorem MatrixApproximation.normalized_hessian (h : MatrixApproximation o u f B U)
    (hu : Continuous u) (hd : ContDiffOn ℝ 1 u (ball o 2))
    (ht : 0 < t) (ht' : t ≤ 1/8) :
    WeakComplexHessian o (13/8) (normalized u t)
      (fun z => (t^2)⁻¹ • (averageHessian u t z - U z)) ∧
    MemLp (fun z => (t^2)⁻¹ • (averageHessian u t z - U z)) ⊤
      (volume.restrict (ball o (13/8))) := by
  have hg (z : X) (hz : z ∈ closedBall o (13/8)) := green_two_large hd ht ht' hz
  have hm : MemLp (averageHessian u t) ⊤ (volume.restrict (ball o (13/8))) :=
    memLp_on_ball (fun z hz => (hessian_continuous_at (hg z hz)).continuousWithinAt) _
  refine ⟨(classical_complex hg).sub_div h.neighborhood.1
    (continuous_green hu ht.le) hu hm h.neighborhood.2 (t^2),?_⟩
  exact (hm.sub h.neighborhood.2).const_smul ((t^2)⁻¹)

end PDEWeak.Rough
