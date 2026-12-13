import PDEWeak.Profile
import CriticalMT.WeakSmooth
import KEBall.CegrellSmoothFunctional
import KEBall.DirichletClosedBallExtension
import KEBall.LogDetConcavity
import KEBall.RayODE

/-!
# From a smooth representative to the normalized mean field equation

The partition function in real coordinates uses normalized ball volume.
The change of variables below depends only on the values in the open ball.
This allows the exterior of a closed-ball representative to be replaced
by a smooth extension without changing the coefficient.
-/

set_option autoImplicit false

open Filter MeasureTheory Metric Set
open scoped ComplexOrder ContDiff ENNReal Topology
open KEBall KEBall.BedfordTaylor KEBall.MoserTrudinger CriticalMT
open PshLines.FirstPass (ComplexModel)

namespace PDEWeak

local notation "modelHessian" => PshLines.FirstPass.MongeAmpere.complexHessian

variable {n : ℕ} {Λ : ℝ} {u w : ComplexModel n → ℝ}

/-- The real-coordinate partition function is the Euclidean one divided
by the volume of the complex unit ball. -/
theorem partition_of_representative (hn : 0 < n) {v : E n → ℝ}
    (hs : SmoothNear (closedUnitBall n) v)
    (he : ∀ x ∈ unitBall n, v x = u (complexCoordinates n x)) :
    MeanField.Z v = ((n.factorial : ℝ) / Real.pi^n) *
      Weak.Z (fun x => (u x : EReal)) := by
  have hmean : meanExp (fun x => (u x : EReal)) = meanExp (realModelPotential v) := by
    unfold meanExp
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (complexUnitBall n).isOpen.measurableSet] with z hz
    have hmem : (complexCoordinates n).symm z ∈ unitBall n :=
      mem_ball_zero_iff.mpr (((complexCoordinates n).symm.norm_map z).trans_lt
        (mem_ball_zero_iff.mp hz))
    simp only [realModelPotential, he _ hmem, LinearIsometryEquiv.apply_symm_apply]
  have hZ : meanExp (fun x => (u x : EReal)) = ENNReal.ofReal (MeanField.Z v) := by
    rw [hmean, meanExp_eq, exponentialIntegral_realModelPotential hn hs]
    simp only [normalizingIntegral, MeanField.Z, neg_one_mul]
  have hz : 0 ≤ MeanField.Z v := integral_nonneg (fun _ => (Real.exp_pos _).le)
  have hreal := congrArg ENNReal.toReal hZ.symm
  rw [meanExp, ENNReal.toReal_mul, ENNReal.toReal_ofReal hz,
    ENNReal.toReal_ofReal (by positivity)] at hreal
  exact hreal

private theorem meanField_of_representative (h : BoundedSolution Λ u) (hn : 0 < n)
    {v : E n → ℝ} (hs : SmoothNear (closedUnitBall n) v)
    (hv : EqOn v (w ∘ complexCoordinates n) (closedUnitBall n))
    (he : EqOn w u (complexUnitBall n))
    (hb : EqOn w 0 (sphere (0 : ComplexModel n) 1))
    (hp : ∀ x ∈ complexUnitBall n, (modelHessian w x).PosDef)
    (hd : ∀ x ∈ complexUnitBall n,
      (modelHessian w x).det.re = coefficient Λ u * Real.exp (-w x)) :
    MeanField.Solution Λ v := by
  have hmem (x : E n) (hx : x ∈ unitBall n) : complexCoordinates n x ∈ complexUnitBall n :=
    mem_ball_zero_iff.mpr (((complexCoordinates n).norm_map x).trans_lt (mem_ball_zero_iff.mp hx))
  have hz := partition_of_representative (u := u) hn hs (fun x hx =>
    (hv (ball_subset_closedBall hx)).trans (he (hmem x hx)))
  have hcoeff : Λ / (2 * Real.pi)^n / MeanField.Z v = coefficient Λ u := by
    have hpos := Weak.Z_pos hn (h.toWeak hn).mem
    rw [hz, coefficient, mul_pow]
    field_simp
  have hh (x : E n) (hx : x ∈ unitBall n) :
      KEBall.complexHessian v x = modelHessian w (complexCoordinates n x) := by
    have heq : v =ᶠ[𝓝 x] w ∘ complexCoordinates n := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact hv (ball_subset_closedBall hy)
    have hc := (hs.contDiffAt (ball_subset_closedBall hx)).congr_of_eventuallyEq heq.symm
    rw [complexHessian_congr_of_eventuallyEq heq, ← complexHessian_coordinates hc]
    simp only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨h.positive, ?_⟩
  rw [hcoeff]
  refine ⟨h.coefficient_pos hn, hs, ?_, ?_, ?_⟩
  · intro x hx
    rw [hh x hx]
    exact hp _ (hmem x hx)
  · intro x hx
    rw [hh x hx, posDef_det_eq_ofReal_re (hp _ (hmem x hx)), hd _ (hmem x hx),
      hv (ball_subset_closedBall hx), Function.comp_apply, Complex.ofReal_mul]
  · intro x hx
    apply (hv (sphere_subset_closedBall hx)).trans
    exact hb (mem_sphere_zero_iff_norm.mpr
      (((complexCoordinates n).norm_map x).trans (mem_sphere_zero_iff_norm.mp hx)))

/-- A representative smooth on a neighborhood of the closed ball yields
the same smooth solution in real coordinates. -/
theorem BoundedSolution.meanField (h : BoundedSolution Λ u) (hn : 0 < n)
    {w : ComplexModel n → ℝ} (hs : SmoothNear (closedBall (0 : ComplexModel n) 1) w)
    (he : EqOn w u (complexUnitBall n)) (hb : EqOn w 0 (sphere (0 : ComplexModel n) 1))
    (hp : ∀ x ∈ complexUnitBall n, (modelHessian w x).PosDef)
    (hd : ∀ x ∈ complexUnitBall n,
      (modelHessian w x).det.re = coefficient Λ u * Real.exp (-w x)) :
    MeanField.Solution Λ (w ∘ complexCoordinates n) := by
  refine meanField_of_representative (w := w) h hn ?_ (fun _ _ => rfl) he hb hp hd
  obtain ⟨U, hU, hsub, hs⟩ := hs
  refine ⟨(complexCoordinates n) ⁻¹' U, hU.preimage (complexCoordinates n).continuous,
    ?_, hs.comp (complexCoordinates n).toContinuousLinearEquiv.contDiff.contDiffOn
      (fun _ hx => hx)⟩
  intro x hx
  exact hsub (mem_closedBall_zero_iff.mpr
    (((complexCoordinates n).norm_map x).trans_le (mem_closedBall_zero_iff.mp hx)))

/-- Smoothness up to the sphere suffices after choosing an extension.
The resulting real-coordinate solution agrees on the entire closed ball. -/
theorem BoundedSolution.exists_meanField (h : BoundedSolution Λ u) (hn : 0 < n)
    {w : ComplexModel n → ℝ} (hs : ContDiffOn ℝ ∞ w (closedBall (0 : ComplexModel n) 1))
    (he : EqOn w u (complexUnitBall n)) (hb : EqOn w 0 (sphere (0 : ComplexModel n) 1))
    (hp : ∀ x ∈ complexUnitBall n, (modelHessian w x).PosDef)
    (hd : ∀ x ∈ complexUnitBall n,
      (modelHessian w x).det.re = coefficient Λ u * Real.exp (-w x)) :
    ∃ v : E n → ℝ, MeanField.Solution Λ v ∧
      EqOn v (w ∘ complexCoordinates n) (closedUnitBall n) := by
  have hc : ContDiffOn ℝ ∞ (w ∘ complexCoordinates n) (closedUnitBall n) := by
    apply hs.comp (complexCoordinates n).toContinuousLinearEquiv.contDiff.contDiffOn
    intro x hx
    exact mem_closedBall_zero_iff.mpr
      (((complexCoordinates n).norm_map x).trans_le (mem_closedBall_zero_iff.mp hx))
  obtain ⟨v, hv, hvw⟩ := exists_smoothNear_closedUnitBall_of_contDiffOn hc
  exact ⟨v, meanField_of_representative h hn hv hvw he hb hp hd, hvw⟩

end PDEWeak
