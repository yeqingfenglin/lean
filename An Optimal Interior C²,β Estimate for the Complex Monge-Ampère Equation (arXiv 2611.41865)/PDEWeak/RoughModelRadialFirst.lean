import PDEWeak.RoughModelDef

/-! # First derivatives of a profile in the first complex coordinate -/
set_option autoImplicit false
set_option maxHeartbeats 620000
open Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
namespace PDEWeak.RoughModel

private def coord : Space →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 2) : Space →L[ℂ] ℂ).restrictScalars ℝ

theorem radial_smooth : ContDiff ℝ ∞ radial := (contDiff_norm_sq ℝ).comp coord.contDiff

theorem radial_fderiv (z a : Space) : fderiv ℝ radial z a = 2 * ⟪z 0, a 0⟫ := by
  have hs : HasFDerivAt radial ((2 • innerSL ℝ (z 0)).comp coord) z :=
    (hasStrictFDerivAt_norm_sq (coord z)).hasFDerivAt.comp z coord.hasFDerivAt
  rw [hs.fderiv]
  change (2 • innerSL ℝ (z 0) : ℂ →L[ℝ] ℝ) (a 0) = _
  simp [two_smul,two_mul]

theorem radial_first {F : ℝ → ℝ} {ε : ℝ} {z : Space}
    (h : DifferentiableAt ℝ F (radial z + ε)) (a : Space) :
    fderiv ℝ (fun y : Space => F (radial y + ε)) z a =
      2 * deriv F (radial z + ε) * ⟪z 0, a 0⟫ := by
  have hs := ((radial_smooth.differentiable (by simp) z).hasFDerivAt.add_const ε)
  have hd := h.hasDerivAt.comp_hasFDerivAt z hs
  change fderiv ℝ (F ∘ (fun y => radial y + ε)) z a = _
  rw [hd.fderiv,smul_apply,smul_eq_mul,radial_fderiv]
  ring

end PDEWeak.RoughModel
