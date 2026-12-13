import PDEWeak.Extension

/-!
# An explicit subsolution for the smooth parabolic Dirichlet problems

For scalar lateral data, adding a sufficiently large multiple of the ball
defining function gives a smooth strictly plurisubharmonic subsolution.
The coefficient may depend on the approximant. No derivative estimates
uniform at time zero are needed for this construction.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Metric Set
open scoped ComplexOrder ContDiff
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere

namespace PDEWeak

variable {n : ℕ} {w : ComplexModel n → ℝ} {φ : ℝ → ℝ}

/-- The spatial and temporal conditions on the barrier can be met by a
single positive coefficient. The spatial bound uses only a Lipschitz
constant of the initial data on the closed ball. -/
theorem do_barrier_scale (hn : 0 < n) (hw : ContDiff ℝ ∞ w)
    (hw0 : EqOn w 0 (sphere (0 : ComplexModel n) 1))
    (hφ : ContDiff ℝ ∞ φ) (b : ℝ) :
    ∃ A : ℝ, 0 < A ∧
      (∀ x ∈ closedBall (0 : ComplexModel n) 1, A * (‖x‖ ^ 2 - 1) ≤ w x) ∧
      (∀ t ∈ Icc 0 (1/2 : ℝ), ((1-t)^n * b) * Real.exp (deriv φ t) ≤ A^n) := by
  obtain ⟨L,hL⟩ := hw.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : ComplexModel n) 1) (isCompact_closedBall _ _)
  let F (t : ℝ) := ((1-t)^n * b) * Real.exp (deriv φ t)
  have hF : Continuous F :=
    (((continuous_const.sub continuous_id').pow n).mul continuous_const).mul
      (Real.continuous_exp.comp (hφ.continuous_deriv (by simp)))
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := 0) (b := (1/2 : ℝ))).bddAbove_image hF.continuousOn
  let A : ℝ := max (max 1 M) (max (L : ℝ) |w 0|)
  have hA1 : 1 ≤ A := (le_max_left _ M).trans (le_max_left _ _)
  have hAL : (L : ℝ) ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨A, zero_lt_one.trans_le hA1, ?_, ?_⟩
  · intro x hx
    by_cases hx0 : x = 0
    · have hA0 : |w 0| ≤ A := (le_max_right _ _).trans (le_max_right _ _)
      simpa [hx0] using (abs_le.mp hA0).1
    have hxpos := norm_pos_iff.mpr hx0
    have hx1 := mem_closedBall_zero_iff.mp hx
    let y := ‖x‖⁻¹ • x
    have hy : ‖y‖ = 1 := by
      simp [y, norm_smul, hxpos.ne']
    have hyS : y ∈ sphere (0 : ComplexModel n) 1 := mem_sphere_zero_iff_norm.mpr hy
    have hyw : w y = 0 := hw0 hyS
    have hd : dist x y = 1 - ‖x‖ := by
      have hxy : x - y = (‖x‖ - 1) • y := by
        rw [sub_smul, one_smul, show ‖x‖ • y = x by simp [y, smul_smul, hxpos.ne']]
      rw [dist_eq_norm, hxy, norm_smul, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr hx1), neg_sub, hy, mul_one]
    have h := hL.dist_le_mul x hx y (sphere_subset_closedBall hyS)
    rw [hyw, dist_zero_right, Real.norm_eq_abs, hd] at h
    have hle : (L : ℝ) * (1 - ‖x‖) ≤ A * (1 - ‖x‖ ^ 2) := by
      apply mul_le_mul hAL _ (sub_nonneg.mpr hx1) (zero_le_one.trans hA1)
      nlinarith [mul_nonneg hxpos.le (sub_nonneg.mpr hx1)]
    linarith [(abs_le.mp (h.trans hle)).1]
  · intro t ht
    exact (show F t ≤ M from hM ⟨t,ht,rfl⟩).trans
      (((le_max_right 1 M).trans (le_max_left _ _)).trans (le_self_pow₀ hA1 hn.ne'))

/-- A smooth subsolution for the Hou–Li problem with zero initial
boundary trace and smooth spatially constant lateral data. -/
theorem do_subsolution (hn : 0 < n) (hw : ContDiff ℝ ∞ w)
    (hw0 : EqOn w 0 (sphere (0 : ComplexModel n) 1))
    (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0) (b : ℝ) :
    ∃ U : ℝ → ComplexModel n → ℝ, ContDiff ℝ ∞ (Function.uncurry U) ∧
      (∀ x ∈ closedBall (0 : ComplexModel n) 1, U 0 x ≤ w x) ∧
      (∀ t : ℝ, ∀ x ∈ sphere (0 : ComplexModel n) 1, U t x = φ t) ∧
      (∀ t ∈ Icc 0 (1/2 : ℝ), ∀ x : ComplexModel n, (complexHessian (U t) x).PosDef ∧
        ∃ d, HasDerivAt (fun s => U s x) d t ∧
          ((1-t)^n * b) * Real.exp d ≤ (complexHessian (U t) x).det.re) := by
  obtain ⟨A,hA,hi,he⟩ := do_barrier_scale hn hw hw0 hφ b
  let ρ (x : ComplexModel n) := ‖x‖ ^ 2 - 1
  let U (t : ℝ) (x : ComplexModel n) := φ t + A * ρ x
  have hρ : ContDiff ℝ ∞ ρ := (contDiff_norm_sq ℝ).sub contDiff_const
  refine ⟨U, (hφ.comp contDiff_fst).add (contDiff_const.mul (hρ.comp contDiff_snd)), ?_, ?_, ?_⟩
  · intro x hx
    simpa only [U, ρ, hφ0, zero_add] using hi x hx
  · intro t x hx
    simp [U, ρ, mem_sphere_zero_iff_norm.mp hx]
  · intro t ht x
    have hρ2 : ContDiffAt ℝ 2 ρ x :=
      hρ.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
    have hQ : complexHessian ρ x = 1 := by
      have heq : ρ = (fun z : ComplexModel n => ‖z‖ ^ 2) + fun _ => (-1 : ℝ) :=
        funext fun _ => sub_eq_add_neg _ _
      rw [heq, complexHessian_add (contDiff_norm_sq ℝ).contDiffAt contDiffAt_const,
        complexHessian_const, add_zero, complexHessian_norm_sq]
    have hU : complexHessian (U t) x = (A : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      have heq : U t = (fun _ : ComplexModel n => φ t) + A • ρ := by
        ext z
        simp [U]
      have hs : ContDiffAt ℝ 2 (A • ρ) x := hρ2.const_smul A
      rw [heq, complexHessian_add (u := fun _ => φ t) contDiffAt_const hs,
        complexHessian_const, zero_add, complexHessian_smul hρ2, hQ]
    rw [hU]
    refine ⟨Matrix.PosDef.one.smul (show (0 : ℂ) < A by exact_mod_cast hA), deriv φ t,
      ((hφ.differentiable (by simp) t).hasDerivAt.add_const (A * ρ x)), ?_⟩
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← Complex.ofReal_pow,
      Complex.ofReal_re]
    exact he t ht

end PDEWeak
