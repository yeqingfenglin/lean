import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected

/-! # The unitary affine form of a holomorphic Euclidean isometry -/

noncomputable section
namespace KahlerRigidity

/-- Translation differences are bounded and entire. Differentiating their
constancy at zero identifies the linear part over ℂ. -/
theorem isometry_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (τ : E ≃ᵢ E) (hd : Differentiable ℂ τ) :
    ∃ U : E ≃ₗᵢ[ℂ] E, ∀ z, τ z = U z + τ 0 := by
  have hder (x : E) : fderiv ℂ τ x = fderiv ℂ τ 0 := by
    let g := fun z => τ (z + x) - τ z
    have hg : Differentiable ℂ g :=
      (hd.comp (differentiable_id.add (differentiable_const x))).sub hd
    have hb : Bornology.IsBounded (Set.range g) := by
      apply isBounded_iff_forall_norm_le.mpr
      refine ⟨‖x‖, ?_⟩
      rintro _ ⟨z,rfl⟩
      unfold g
      rw [← dist_eq_norm, τ.isometry.dist_eq]
      simp [dist_eq_norm]
    have he : τ ∘ (fun z => z + x) = (fun z => τ z + g 0) := by
      funext z
      exact sub_eq_iff_eq_add'.mp (hg.apply_eq_apply_of_bounded hb z 0)
    have h₁ := (hd ((0:E) + x)).hasFDerivAt.comp (0 : E)
      ((hasFDerivAt_id (𝕜 := ℂ) _).add_const x)
    have h₂ := (hd 0).hasFDerivAt.add_const (g 0)
    rw [← he] at h₂
    simpa using h₁.unique h₂
  let A := fderiv ℂ τ 0
  have h : (τ : E → E) = fun x => A x + τ 0 := by
    apply eq_of_fderiv_eq hd (A.differentiable.add (differentiable_const _)) _ 0 (by simp)
    intro x
    change fderiv ℂ τ x = fderiv ℂ (fun y => A y + τ 0) x
    rw [(A.hasFDerivAt.add_const _).fderiv]
    exact hder x
  let U : E →ₗᵢ[ℂ] E :=
    { toLinearMap := A.toLinearMap
      norm_map' := by
        intro x
        have hx : τ x = A x + τ 0 := congrFun h x
        change ‖A x‖ = ‖x‖
        rw [eq_sub_of_add_eq hx.symm, ← dist_eq_norm, τ.isometry.dist_eq, dist_zero_right] }
  have hs : Function.Surjective U := by
    intro y
    obtain ⟨x,hx⟩ := τ.surjective (y + τ 0)
    exact ⟨x, add_right_cancel ((congrFun h x).symm.trans hx)⟩
  exact ⟨LinearIsometryEquiv.ofSurjective U hs, congrFun h⟩

/-- Theorem 2.8 in the standard orthonormal basis. -/
theorem unitary_affine {σ : Type*} [Fintype σ] [DecidableEq σ]
    (τ : EuclideanSpace ℂ σ ≃ᵢ EuclideanSpace ℂ σ) (hd : Differentiable ℂ τ) :
    ∃ U : EuclideanSpace ℂ σ ≃ₗᵢ[ℂ] EuclideanSpace ℂ σ,
      U.toMatrix (EuclideanSpace.basisFun σ ℂ).toBasis
        (EuclideanSpace.basisFun σ ℂ).toBasis ∈ Matrix.unitaryGroup σ ℂ ∧
      ∀ z, τ z = U z + τ 0 := by
  obtain ⟨U,hU⟩ := isometry_affine τ hd
  exact ⟨U,U.toMatrix_mem_unitaryGroup _ _,hU⟩

end KahlerRigidity
