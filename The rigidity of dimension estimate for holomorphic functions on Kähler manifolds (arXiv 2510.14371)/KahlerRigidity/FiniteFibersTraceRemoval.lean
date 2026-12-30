import KahlerRigidity.Euclidean

/-!
# Clearing a polynomial divisor in the sheet product

A single factor of the defining polynomial makes the bounded product
continuous at the exceptional hypersurface. A second factor gives zero
derivative there. The multivariable Liouville theorem now applies.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MvPolynomial Asymptotics
open scoped Topology

namespace KahlerRigidity.CheegerColding.GrowthFieldGenerators

variable {ι : Type*} [Fintype ι]

local notation "Z" => (ι → ℂ)

theorem clear_divisor {f H : Z → ℂ} {l m : ℕ} {C : ℝ} (hc : 0 ≤ C)
    (hh : Differentiable ℂ H) (hw : HasGrowth 0 l H)
    (hf : ∀ u, H u ≠ 0 → DifferentiableAt ℂ f u)
    (hb : ∀ u, H u ≠ 0 → ‖f u‖ ≤ C * (1 + ‖u‖)^m) :
    ∃ P : MvPolynomial ι ℂ, ∀ u, eval u P = H u * f u * H u := by
  let φ := fun u => H u * f u
  have hnorm (u) : ‖φ u‖ ≤ ‖H u‖ * (C * (1 + ‖u‖)^m) := by
    unfold φ
    rw [norm_mul]
    by_cases h : H u = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left (hb u h) (norm_nonneg _)
  have hd : Differentiable ℂ (fun u => φ u * H u) := by
    intro z
    by_cases hz : H z = 0
    · have ht : Tendsto φ (𝓝 z) (𝓝 0) := by
        refine squeeze_zero_norm hnorm ?_
        have h : Continuous (fun u => ‖H u‖ * (C * (1 + ‖u‖)^m)) :=
          hh.continuous.norm.mul (continuous_const.mul ((continuous_const.add continuous_id.norm).pow _))
        simpa [hz] using h.tendsto z
      have hl := (isLittleO_one_iff ℝ).mpr ht
      suffices HasFDerivAt (fun u => φ u * H u) (0 : Z →L[ℂ] ℂ) z from this.differentiableAt
      rw [hasFDerivAt_iff_isLittleO]
      simpa only [hz,sub_zero,mul_zero,zero_apply,one_mul,isLittleO_norm_right]
        using hl.mul_isBigO (hh z).isBigO_sub.norm_right
    · exact ((hh z).mul (hf z hz)).mul (hh z)
  obtain ⟨M,hM,h⟩ := hw
  have hg : HasGrowth 0 (l+m+l) (fun u => φ u * H u) := by
    refine ⟨M*C*M,by positivity,fun u => ?_⟩
    rw [norm_mul,pow_add,pow_add]
    have hn := hnorm u
    rw [← dist_zero_left u] at hn
    refine (mul_le_mul (hn.trans (mul_le_mul_of_nonneg_right (h u) (by positivity)))
      (h u) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  obtain ⟨P,_,hp⟩ := polynomial_of_differentiable_growth hd hg
  exact ⟨P,hp⟩

end KahlerRigidity.CheegerColding.GrowthFieldGenerators
