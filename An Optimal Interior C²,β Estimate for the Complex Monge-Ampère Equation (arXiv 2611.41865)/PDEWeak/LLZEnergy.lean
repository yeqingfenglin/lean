import PDEWeak.LLZPositive

/-!
# The trace energy of the Kähler metric

The trace of the complex Hessian has a linearized Laplacian equal to
this energy on the region of constant determinant.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open KEBall KEBallProbe Matrix Filter Set
open scoped ComplexOrder ContDiff BigOperators Matrix Matrix.Norms.Elementwise Topology
noncomputable section

namespace PDEWeak.Calabi
variable {n : ℕ}

def Q (u : E n → ℝ) (x : E n) : ℝ :=
  ∑ i, ((complexHessian u x)⁻¹ * Z i (complexHessian u) x * (complexHessian u x)⁻¹ *
    (Z i (complexHessian u) x)ᴴ).trace.re

def trG (u : E n → ℝ) (x : E n) := (complexHessian u x).trace.re

variable {u : E n → ℝ} {x : E n} {U : Set (E n)} {c : ℝ} {G : Mat n}

theorem Q_eq_gram (hp : (complexHessian u x).PosDef) :
    Q u x = ∑ i, (gram (complexHessian u x) (Γ u i x) (Γ u i x)).re := by
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold gram
  rw [mul_assoc _ (Γ u i x),Γ_lower hp]
  simp only [Γ,Matrix.conjTranspose_mul,hp.inv.isHermitian.eq,mul_assoc]

theorem Q_eq_lap (h : ContDiff ℝ ∞ u) (hU : IsOpen U)
    (hp : ∀ y ∈ U, (complexHessian u y).PosDef)
    (hd : ∀ y ∈ U, (complexHessian u y).det.re = c) (hx : x ∈ U) :
    complexLaplacian u (trG u) x = Q u x := by
  have hh := complexLaplacian_trace_complexHessian_eq_logdet_trace_add h hU hp hx
  have he : (fun y => Real.log (complexHessian u y).det.re) =ᶠ[𝓝 x]
      (fun _ => Real.log c) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [hd y hy]
  have hz : complexHessian (fun _ : E n => Real.log c) x = 0 := by
    ext i j
    have he' : partialBar j (fun _ : E n => (Real.log c : ℂ)) = fun _ => 0 := by
      funext y
      simp [partialBar,dz,rd]
    simp [complexHessian,he',partialZ,dz,rd]
  dsimp only at hh
  rw [complexHessian_congr_of_eventuallyEq he,hz,Matrix.trace_zero,Complex.zero_re,zero_add] at hh
  exact hh

theorem gram_ratio [NeZero n] (hp : G.PosDef) (T : Tensor n) :
    (∑ i, (gram G (T i) (T i)).re) ≤ G.trace.re * (pair G T T).re := by
  let F : Mat n := Matrix.of fun i j => gram G (T i) (T j)
  have hf : F.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · ext i j
      exact gram_star hp _ _
    intro z
    let B := ∑ i, star (z i) • T i
    have h : star z ⬝ᵥ (F *ᵥ z) = gram G B B := by
      unfold B
      rw [gram_sum]
      simp only [gram_smul,gram_sum_right hp,gram_smul_right,star_star,dotProduct,
        Matrix.mulVec,Matrix.of_apply,Pi.star_apply,F]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      ring
    rw [h]
    have hr := gram_star hp B B
    exact Complex.nonneg_iff.mpr ⟨gram_nonneg hp _, by
      have him := congrArg Complex.im hr
      rw [Complex.star_def,Complex.conj_im] at him
      linarith⟩
  have hh := dirichlet_posSemidef_trace_ratio_le hp hf
  rw [div_le_iff₀ (dirichlet_posDef_trace_re_pos hp),mul_comm] at hh
  rw [show F.trace.re = ∑ i, (gram G (T i) (T i)).re from Complex.re_sum _ _] at hh
  have he : (G⁻¹ * F).trace = pair G T T := by
    rw [Matrix.trace_mul_comm]
    simp only [pair,contract,smul_eq_mul,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,F,
      Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rwa [he] at hh

end PDEWeak.Calabi
