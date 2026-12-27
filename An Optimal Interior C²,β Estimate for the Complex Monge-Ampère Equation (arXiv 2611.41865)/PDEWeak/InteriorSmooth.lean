import PDEWeak.LLZLocal
import PDEWeak.ClassicalCoordinates
import KEBall.DirichletNonlinearHolderBootstrap

/-!
# Smooth positive density

The C² solution is its own upper and lower test. We transport the real
Hessian estimate and the resulting classical equation through the
coordinate isometry, then apply the local nonlinear Hölder bootstrap.
-/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
open Metric Set TopologicalSpace Filter KEBall InteriorCMA
open scoped NNReal ContDiff ComplexOrder Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocalBedfordTaylorMeasure)
noncomputable section
namespace PDEWeak

variable {n : ℕ} {α β C r : ℝ}
local notation "X" => ComplexModel n
variable {Ω : Opens (ComplexModel n)} {u f : ComplexModel n → ℝ} {p : ComplexModel n}

/-- Move the full two-point Hessian estimate to the interleaved real
coordinates of the nonlinear elliptic bootstrap. -/
theorem C2BetaBound.real_coordinates (h : C2BetaBound u (ball p r) β C)
    (hr : 0 < r) (hC : 0 < C) (hβ : 0 < β) :
    HasDirichletHolderAt 2 β.toNNReal (u ∘ complexCoordinates n)
      ((complexCoordinates n).symm p) := by
  let e := complexCoordinates n
  have hm : MapsTo e (ball (e.symm p) r) (ball p r) := by
    intro x hx
    rw [mem_ball,← e.apply_symm_apply p,e.isometry.dist_eq]
    exact hx
  refine ⟨r,hr,h.smooth.comp e.toContinuousLinearEquiv.contDiff.contDiffOn hm,
    C.toNNReal,dirichlet_holderOn_iterated_two_iff.mpr ?_⟩
  apply dirichlet_holderOnWith_of_norm_sub_le
  intro x hx y hy
  rw [Real.coe_toNNReal _ hC.le,Real.coe_toNNReal _ hβ.le]
  have hb := h.holder _ (hm hy) _ (hm hx)
  rw [e.isometry.dist_eq,dist_eq_norm] at hb
  let B := fderiv ℝ (fderiv ℝ u) (e x) - fderiv ℝ (fderiv ℝ u) (e y)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro w hw
  change ‖fderiv ℝ (fderiv ℝ (u ∘ complexCoordinates n)) x v w -
    fderiv ℝ (fderiv ℝ (u ∘ complexCoordinates n)) y v w‖ ≤ _
  rw [realHessian_complexCoordinates,realHessian_complexCoordinates]
  change ‖B (e v) (e w)‖ ≤ _
  have ht := ((B (e v)).le_opNorm (e w)).trans
    (mul_le_mul_of_nonneg_right (B.le_opNorm (e v)) (norm_nonneg _))
  rw [e.norm_map,e.norm_map,hv,hw,mul_one,mul_one] at ht
  exact ht.trans hb

/-- A local C² Hölder estimate suffices for interior smoothness at
the centre. The equation and strict ellipticity are consequences of the
weak equation and the positive density. -/
theorem BTSolution.smooth_at_of_holder (he : BTSolution Ω u f)
    (hn : 0 < n) (hβ : 0 < β) (hβ1 : β < 1) (hr : 0 < r) (hC : 0 < C)
    (hi : ball p r ⊆ Ω) (hu : C2BetaBound u (ball p r) β C)
    (hf : ContDiffOn ℝ ∞ f Ω) (hpos : ∀ x ∈ Ω, 0 < f x) :
    ContDiffAt ℝ ∞ u p := by
  let V : Opens X := ⟨ball p r,isOpen_ball⟩
  let e := complexCoordinates n
  let w := u ∘ e
  let S := e ⁻¹' ball p r
  have hS : IsOpen S := isOpen_ball.preimage e.continuous
  have hp : e.symm p ∈ S := by
    change e (e.symm p) ∈ ball p r
    rw [e.apply_symm_apply]
    exact mem_ball_self hr
  have ht (x : E n) (hx : x ∈ S) : (complexHessian w x).PosDef ∧
      (complexHessian w x).det.re = (f ∘ e) x := by
    have hd := hu.smooth.contDiffAt (isOpen_ball.mem_nhds (show e x ∈ ball p r from hx))
    have hw : ContDiffAt ℝ 2 w x :=
      hd.comp x e.toContinuousLinearEquiv.contDiff.contDiffAt
    have hcoord := complexHessian_coordinates_two hw
    have hw' : w ∘ e.symm = u := by funext z; simp [w]
    rw [hw'] at hcoord
    rw [← hcoord]
    exact (he.restrict (V := V) hi).classical_at hn hu.smooth.continuousOn hx hd
      (hf.continuousOn.continuousAt (Ω.isOpen.mem_nhds (hi hx))) (hpos _ (hi hx))
  have hfe : ContDiffAt ℝ ∞ (f ∘ e) (e.symm p) :=
    (hf.contDiffAt (Ω.isOpen.mem_nhds (hi hp))).comp _ e.toContinuousLinearEquiv.contDiff.contDiffAt
  have hreg := contDiffAt_infty_of_positive_determinant_smooth_density hn hS hp
    (Real.toNNReal_pos.mpr hβ) (show β.toNNReal < 1 by
      rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ hβ.le,NNReal.coe_one]
      exact hβ1)
    (hu.real_coordinates hr hC hβ) hfe (fun x hx => (ht x hx).1) (fun x hx => (ht x hx).2)
  have hback : ContDiffAt ℝ ∞ (w ∘ e.symm) p :=
    hreg.comp p e.symm.toContinuousLinearEquiv.contDiff.contDiffAt
  rwa [show w ∘ e.symm = u by funext z; simp [w]] at hback

/-- Smooth positive density, assuming only local Hölder control of
the gradient. The exponent is the one from the optimal estimate. -/
theorem interior_smooth_local (hn : 2 ≤ n)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (he : IsLocalBedfordTaylorMeasure Ω u (determinantMeasure Ω f))
    (hu : ContDiffOn ℝ 1 u Ω)
    (hg : ∀ x ∈ Ω, ∃ K : ℝ≥0, ∃ s ∈ 𝓝 x, HolderOnWith K α.toNNReal (fderiv ℝ u) s)
    (hf : ContDiffOn ℝ ∞ f Ω) (hpos : ∀ z ∈ Ω, 0 < f z) :
    ContDiffOn ℝ ∞ u Ω := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hα0 : 0 ≤ α := (sub_nonneg.mpr
    ((div_le_one (show (0:ℝ) < n by linarith)).mpr hn')).trans hα.le
  have hs := BTSolution.of_continuous_density he hf.continuousOn hpos
  have hβ : 0 < (1:ℝ)/2 := by norm_num
  have hβ1 : (1:ℝ)/2 < 1 := by norm_num
  have hest := interior_c2beta_domain hn hα hα1 hβ hβ1
  intro x hx
  obtain ⟨r,hr,hi⟩ := (nhds_basis_closedBall (x := x)).mem_iff.mp (Ω.isOpen.mem_nhds hx)
  obtain ⟨K,hK⟩ := (hf.mono hi).exists_lipschitzOnWith (by simp)
    (convex_closedBall x r) (isCompact_closedBall x r)
  obtain ⟨L,hL⟩ := HolderOnWith.exists_holderOnWith_of_le
    ⟨K,holderOnWith_one.mpr hK⟩ (show ((1:ℝ)/2).toNNReal ≤ 1 by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hβ.le,NNReal.coe_one]
      exact hβ1.le) isBounded_closedBall
  obtain ⟨ρ,C,hρ,hC,hsub,hreg⟩ := hest.near hα0 hβ hx hs (hpos x hx) hu (hg x hx)
    ⟨L,_,closedBall_mem_nhds x hr,hL⟩
  exact (hs.smooth_at_of_holder (by omega) hβ hβ1 hρ hC hsub hreg hf hpos).contDiffWithinAt

/-- Corollary 1.1 of arXiv:2611.41865, with no boundary conditions and
no uniform lower density bound. -/
theorem interior_smooth (hn : 2 ≤ n)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (he : IsLocalBedfordTaylorMeasure Ω u (determinantMeasure Ω f))
    (hu : ContDiffOn ℝ 1 u Ω)
    (hg : ∃ K : ℝ≥0, HolderOnWith K α.toNNReal (fderiv ℝ u) Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hpos : ∀ z ∈ Ω, 0 < f z) :
    ContDiffOn ℝ ∞ u Ω := by
  obtain ⟨K,hK⟩ := hg
  exact interior_smooth_local hn hα hα1 he hu
    (fun x hx => ⟨K,_,Ω.isOpen.mem_nhds hx,hK⟩) hf hpos

end PDEWeak
