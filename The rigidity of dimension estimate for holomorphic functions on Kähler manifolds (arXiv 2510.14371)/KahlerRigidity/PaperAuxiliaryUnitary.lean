import KahlerRigidity.Unitary

/-!
# The biholomorphic isometry group in matrix coordinates

A unitary matrix and a translation give a biholomorphic isometry.
The inverse is the conjugate transpose applied after subtracting the
translation. Conversely all biholomorphic isometries have this form.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open Matrix
open scoped InnerProductSpace Matrix ComplexConjugate

namespace KahlerRigidity

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

local notation "E" => EuclideanSpace ℂ σ

theorem matrix_composition (A B : Matrix σ σ ℂ) (h : A * B = 1) (x : E) :
    toEuclideanLin A (toEuclideanLin B x) = x := by
  change WithLp.toLp 2 (A *ᵥ (B *ᵥ x.ofLp)) = x
  rw [mulVec_mulVec,h,one_mulVec,WithLp.toLp_ofLp]

theorem unitary_norm {A : Matrix σ σ ℂ} (h : A ∈ unitaryGroup σ ℂ) (x : E) :
    ‖toEuclideanLin A x‖ = ‖x‖ := by
  have hA : Aᴴ * A = 1 := mem_unitaryGroup_iff'.mp h
  have he : ⟪toEuclideanLin A x, toEuclideanLin A x⟫_ℂ = ⟪x,x⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
      show (toEuclideanLin A x).ofLp = A *ᵥ x.ofLp by rfl,star_mulVec,dotProduct_comm,dotProduct_mulVec,
      vecMul_vecMul,hA,vecMul_one,dotProduct_comm]
  rw [norm_eq_sqrt_re_inner (𝕜:=ℂ),he,norm_eq_sqrt_re_inner (𝕜:=ℂ)]

/-- The isometry defined by the prescribed unitary matrix and translation. -/
def unitaryTranslation (A : Matrix σ σ ℂ) (h : A ∈ unitaryGroup σ ℂ) (c : E) :
    E ≃ᵢ E where
  toFun z := toEuclideanLin A z + c
  invFun w := toEuclideanLin Aᴴ (w-c)
  left_inv z := by
    dsimp only
    rw [add_sub_cancel_right]
    exact matrix_composition _ _ (mem_unitaryGroup_iff'.mp h) _
  right_inv w := by
    dsimp only
    rw [matrix_composition A Aᴴ (mem_unitaryGroup_iff.mp h),sub_add_cancel]
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm,add_sub_add_right_eq_sub,←map_sub,unitary_norm h,dist_eq_norm]

theorem unitaryTranslation_holomorphic (A : Matrix σ σ ℂ) (h : A ∈ unitaryGroup σ ℂ)
    (c : E) : Differentiable ℂ (unitaryTranslation A h c) ∧
      Differentiable ℂ (unitaryTranslation A h c).symm := by
  constructor
  · exact (toEuclideanLin A).toContinuousLinearMap.differentiable.add (differentiable_const _)
  exact (toEuclideanLin Aᴴ).toContinuousLinearMap.differentiable.comp (differentiable_id.sub (differentiable_const _))

/-- Theorem 2.8. The forward and inverse formulas use the same matrix. -/
theorem theorem_2_8 (τ : E ≃ᵢ E) (hd : Differentiable ℂ τ) :
    ∃ A : Matrix σ σ ℂ, A ∈ unitaryGroup σ ℂ ∧
      (∀ z, τ z = toEuclideanLin A z + τ 0) ∧
      (∀ z, τ.symm z = toEuclideanLin Aᴴ (z-τ 0)) ∧ Differentiable ℂ τ.symm := by
  obtain ⟨U,hU,he⟩ := unitary_affine τ hd
  let b := (EuclideanSpace.basisFun σ ℂ).toBasis
  let A := U.toMatrix b b
  have hlin : toEuclideanLin A = U.toLinearEquiv.toLinearMap := by
    rw [toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_toMatrix _ _ _
  let F := unitaryTranslation A hU (τ 0)
  have hF : τ = F := by
    ext1 z
    change τ z = toEuclideanLin A z + τ 0
    rw [hlin]
    exact he z
  have hi : τ.symm = F.symm := congrArg IsometryEquiv.symm hF
  refine ⟨A,hU,fun z => DFunLike.congr_fun hF z,fun z => DFunLike.congr_fun hi z,?_⟩
  rw [hi]
  exact (unitaryTranslation_holomorphic A hU _).2

theorem biholomorphic_isometry_iff (F G : E → E) :
    (Function.LeftInverse G F ∧ Function.RightInverse G F ∧ Isometry F ∧
      Differentiable ℂ F ∧ Differentiable ℂ G) ↔
      ∃ (A : Matrix σ σ ℂ) (c : E), A ∈ unitaryGroup σ ℂ ∧
        (∀ z, F z = toEuclideanLin A z + c) ∧
        (∀ z, G z = toEuclideanLin Aᴴ (z-c)) := by
  constructor
  · rintro ⟨hf,hg,hi,hd,_⟩
    let τ : E ≃ᵢ E := ⟨⟨F,G,hf,hg⟩,hi⟩
    obtain ⟨A,hA,he,hg',_⟩ := theorem_2_8 τ hd
    exact ⟨A,F 0,hA,he,hg'⟩
  rintro ⟨A,c,hA,hf,hg⟩
  let τ := unitaryTranslation A hA c
  have hF : F = τ := funext hf
  have hG : G = τ.symm := funext hg
  rw [hF,hG]
  exact ⟨τ.symm_apply_apply,τ.apply_symm_apply,τ.isometry,unitaryTranslation_holomorphic A hA c⟩

end KahlerRigidity
