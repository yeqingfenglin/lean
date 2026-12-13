import PDEWeak.MeanField
import PDEWeak.TouchPSD
import PDEWeak.UpperTests
import PDEWeak.LowerTests
import KEBall.DirichletSobolevClassical
import KEBall.DirichletNonlinearHolderBootstrap
import KEBall.DirichletAnnularRecovery
import KEBall.DirichletExponentialBoundarySmooth

/-!
# Elliptic bootstrap from one twice differentiable representative

A C² representative of a bounded weak mean field solution serves as its
own upper and lower test. The strictly positive density then yields a
classical elliptic equation. A local Hölder modulus of the second derivative
suffices for the interior bootstrap. Up to the sphere, only C² regularity
and the zero trace are needed to apply the exponential boundary theorem.

The coordinate calculation adapts KEBall.BedfordTaylorSmoothMeasure at
order two using KEBall.complexHessian_real_entry_C2.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000

open Filter Metric Set
open scoped ComplexOrder ContDiff NNReal Topology
open KEBall KEBall.BedfordTaylor
open PshLines.FirstPass (ComplexModel)

namespace PDEWeak

local notation "modelHessian" => PshLines.FirstPass.MongeAmpere.complexHessian

variable {n : ℕ} {Λ : ℝ} {u : ComplexModel n → ℝ} {w : E n → ℝ}

private theorem model_second_derivative (w : E n → ℝ) (z v b : ComplexModel n) :
    PshLines.realHessian (w ∘ (complexCoordinates n).symm) z v b =
      KEBall.realHessian w ((complexCoordinates n).symm z)
        ((complexCoordinates n).symm v) ((complexCoordinates n).symm b) := by
  let e := (complexCoordinates n).symm.toContinuousLinearEquiv
  have h := e.iteratedFDerivWithin_comp_right w
    (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set (E n))) (mem_univ (e z)) 2
  simp only [preimage_univ, iteratedFDerivWithin_univ] at h
  have hvec : (fun i => e (![v, b] i)) = ![e v, e b] := by
    ext i
    fin_cases i <;> rfl
  change PshLines.realHessian (w ∘ e) z v b = KEBall.realHessian w (e z) (e v) (e b)
  simp only [PshLines.realHessian, h, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe, hvec, iteratedFDeriv_two_apply, KEBall.realHessian]
  rfl

/-- Change of Hessian coordinates under pointwise C² regularity. -/
theorem complexHessian_coordinates_two {x : E n} (hw : ContDiffAt ℝ 2 w x) :
    modelHessian (w ∘ (complexCoordinates n).symm) (complexCoordinates n x) =
      KEBall.complexHessian w x := by
  have hre (j : Fin n) :
      (complexCoordinates n).symm (EuclideanSpace.single j (1 : ℂ)) = realDirection j := by
    rw [← complexCoordinates_realDirection, LinearIsometryEquiv.symm_apply_apply]
  have him (j : Fin n) :
      (complexCoordinates n).symm (Complex.I • EuclideanSpace.single j (1 : ℂ)) = imagDirection j := by
    rw [← complexCoordinates_imagDirection, LinearIsometryEquiv.symm_apply_apply]
  ext i j : 1
  rw [PshLines.FirstPass.MongeAmpere.complexHessian, KEBall.complexHessian_real_entry_C2 hw]
  simp only [model_second_derivative, LinearIsometryEquiv.symm_apply_apply,
    PshLines.FirstPass.MongeAmpere.coordinateVector, hre, him]
  push_cast
  ring

/-- Pointwise classical equation of a C² representative. Positivity of the
Hessian is deduced from semipositivity and strict positivity of the density. -/
theorem BoundedSolution.classical_of_C2_slice (h : BoundedSolution Λ u) (hn : 0 < n)
    (hw : ContDiffOn ℝ 2 w (unitBall n))
    (he : ∀ x ∈ unitBall n, w x = u (complexCoordinates n x)) :
    ∀ x ∈ unitBall n, (KEBall.complexHessian w x).PosDef ∧
      (KEBall.complexHessian w x).det.re = coefficient Λ u * Real.exp (-w x) := by
  let v := w ∘ (complexCoordinates n).symm
  have hmem (z : ComplexModel n) (hz : z ∈ complexUnitBall n) :
      (complexCoordinates n).symm z ∈ unitBall n :=
    mem_ball_zero_iff.mpr (((complexCoordinates n).symm.norm_map z).trans_lt
      (mem_ball_zero_iff.mp hz))
  have hv : ContDiffOn ℝ 2 v (complexUnitBall n) :=
    hw.comp (complexCoordinates n).symm.toContinuousLinearEquiv.contDiff.contDiffOn
      (fun z hz => hmem z hz)
  have hvu : EqOn v u (complexUnitBall n) := by
    intro z hz
    simpa only [v, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply] using he _ (hmem z hz)
  have hbt := h.toBT_of_eqOn hn hv.continuousOn hvu
  intro x hx
  let z := complexCoordinates n x
  have hz : z ∈ complexUnitBall n :=
    mem_ball_zero_iff.mpr (((complexCoordinates n).norm_map x).trans_lt (mem_ball_zero_iff.mp hx))
  have hhv : modelHessian v z = KEBall.complexHessian w x :=
    complexHessian_coordinates_two (hw.contDiffAt (isOpen_ball.mem_nhds hx))
  have hvx : v z = w x := by simp [v,z]
  rw [← hhv, ← hvx]
  have hs : ContDiffAt ℝ 2 v z := hv.contDiffAt ((complexUnitBall n).isOpen.mem_nhds hz)
  have hf : ContinuousAt (fun y => coefficient Λ u * Real.exp (-v y)) z :=
    continuousAt_const.mul (Real.continuous_exp.continuousAt.comp hs.continuousAt.neg)
  have ht : ∀ᶠ y in 𝓝 z, v y ≤ v y := Eventually.of_forall (fun _ => le_rfl)
  have hpsd := hbt.upper_psd_at hv.continuousOn hz hs rfl ht
  have hlo : coefficient Λ u * Real.exp (-v z) ≤ (modelHessian v z).det.re :=
    hbt.upper_det hn hv.continuousOn hz hf.lowerSemicontinuousAt hs hpsd rfl ht
  have hp : (modelHessian v z).PosDef := by
    apply hpsd.posDef_iff_det_ne_zero.mpr
    intro hzero
    rw [hzero, Complex.zero_re] at hlo
    exact (mul_pos (h.coefficient_pos hn) (Real.exp_pos _)).not_ge hlo
  exact ⟨hp, le_antisymm
    (hbt.lower_det hn hv.continuousOn hz hf.upperSemicontinuousAt hs hp rfl ht) hlo⟩

/-- The elliptic equation upgrades a C² representative on the closed ball,
with locally Hölder second derivatives in the interior, to a smooth one. -/
theorem BoundedSolution.smooth_of_holder_slice (h : BoundedSolution Λ u) (hn : 0 < n)
    (hw : ContDiffOn ℝ 2 w (closedUnitBall n)) (hb : EqOn w 0 (unitSphere n))
    (he : ∀ x ∈ unitBall n, w x = u (complexCoordinates n x))
    {α : ℝ≥0} (ha : 0 < α) (ha' : α < 1)
    (hh : ∀ x ∈ unitBall n, HasDirichletHolderAt 2 α w x) :
    ContDiffOn ℝ ∞ w (closedUnitBall n) := by
  have hclass := h.classical_of_C2_slice hn (hw.mono ball_subset_closedBall) he
  have hp (x : E n) (hx : x ∈ unitBall n) := (hclass x hx).1
  have heq (x : E n) (hx : x ∈ unitBall n) :
      (KEBall.complexHessian w x).det.re = coefficient Λ u * Real.exp ((-1) * w x) := by
    simpa only [neg_one_mul] using (hclass x hx).2
  have hs : ContDiffOn ℝ ∞ w (unitBall n) := by
    intro x hx
    exact (contDiffAt_infty_of_positive_determinant_exponential hn isOpen_ball hx ha ha'
      (hh x hx) (coefficient Λ u) (-1) hp heq).contDiffWithinAt
  have hf : ContinuousOn (fun z => coefficient Λ u * Real.exp (-w z)) (closedUnitBall n) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hw.continuousOn.neg)
  have hclosed := closedBall_withinHessian_posDef_and_det_of_C2 hw hf
    (fun _ _ => mul_pos (h.coefficient_pos hn) (Real.exp_pos _)) hp
    (fun x hx => (hclass x hx).2)
  exact contDiffOn_closedUnitBall_of_exponential_C2_dirichlet_solution hn hw hs
    (fun _ hx => hb hx) (fun x hx => (hclosed x hx).1) (-1) (coefficient Λ u) heq

end PDEWeak
