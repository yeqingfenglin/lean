import PDEWeak.LLZCompleteSquares
import PDEWeak.LLZEnergy

/-!
# The cutoff in the interior third-order estimate

Use the square of the defining function of the inner ball as weight.
With this power we bound each negative term by a constant
times the product of the inverse trace and the squared norm.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open KEBall KEBallProbe Matrix Filter Set
open scoped ComplexOrder ContDiff BigOperators Matrix Matrix.Norms.Elementwise Topology
noncomputable section

namespace PDEWeak.Calabi
variable {n : ℕ}

variable {u v : E n → ℝ} {x : E n} {c : ℝ} {U : Set (E n)}

theorem product_hessian (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x)
    (i j : Fin n) :
    complexHessian (fun y => u y * v y) x i j =
      (complexHessian u x i j * (v x : ℂ) +
        partialBar j (fun y => (u y : ℂ)) x * partialZ i (fun y => (v y : ℂ)) x) +
      (partialZ i (fun y => (u y : ℂ)) x * partialBar j (fun y => (v y : ℂ)) x +
        (u x : ℂ) * complexHessian v x i j) := by
  let F (y : E n) := (u y : ℂ)
  let H (y : E n) := (v y : ℂ)
  have hf : ContDiffAt ℝ ∞ F x := Complex.ofRealCLM.contDiff.contDiffAt.comp x hu
  have hh : ContDiffAt ℝ ∞ H x := Complex.ofRealCLM.contDiff.contDiffAt.comp x hv
  have hd : partialBar j (fun y => ((u y * v y : ℝ) : ℂ)) =ᶠ[𝓝 x]
      (fun y => partialBar j F y * H y + F y * partialBar j H y) := by
    filter_upwards [(hf.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by norm_num),
      (hh.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by norm_num)] with y hy hy'
    simp only [Complex.ofReal_mul]
    exact dz_mul_differentiableAt (hy.differentiableAt one_ne_zero)
      (hy'.differentiableAt one_ne_zero) _ _
  have hdf : ContDiffAt ℝ ∞ (partialBar j F) x := smoothAt_dz hf _ _
  have hdh : ContDiffAt ℝ ∞ (partialBar j H) x := smoothAt_dz hh _ _
  refine (LogDetAux.dz_congr_of_eventuallyEq hd (realDirection i) (imagDirection i)).trans ?_
  rw [dz_plus (hdf.mul hh) (hf.mul hdh),
    dz_mul_differentiableAt (hdf.differentiableAt (by simp)) (hh.differentiableAt (by simp)),
    dz_mul_differentiableAt (hf.differentiableAt (by simp)) (hdh.differentiableAt (by simp))]
  rfl

/-- We use the square of this weight. -/
def weight (x : E n) : ℝ := (1/8:ℝ)^2 - ‖x‖^2

def gradWeight (x : E n) (i : Fin n) : ℂ := -star (complexCoord x i)

theorem weight_smooth (n : ℕ) : ContDiff ℝ ∞ (weight (n := n)) :=
  contDiff_const.sub (contDiff_norm_sq ℝ)

private theorem first (s : ℝ) : HasDerivAt (fun t : ℝ => ((1/8:ℝ)^2 - t)^2)
    (-2*((1/8:ℝ)^2-s)) s := by
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_neg, mul_one, neg_mul] using!
    (((hasDerivAt_id' s).const_sub ((1/8:ℝ)^2)).pow 2)

private theorem second (s : ℝ) : HasDerivAt (fun t : ℝ => -2*((1/8:ℝ)^2 - t)) 2 s := by
  simpa only [neg_mul_neg,mul_one] using! (((hasDerivAt_id' s).const_sub ((1/8:ℝ)^2)).const_mul (-2))

theorem weight_hessian (x : E n) (i j : Fin n) :
    complexHessian (fun y => weight y ^ 2) x i j =
    -2*(weight x:ℂ) * (1 : Mat n) i j + 2 * (gradWeight x i * star (gradWeight x j)) := by
  have h := complexHessian_radial_profile_entry (fun t _ => first t) (second (‖x‖^2))
    (x := x) i j
  refine h.trans ?_
  simp only [gradWeight,weight,star_neg,star_star,Matrix.one_apply,Complex.ofReal_mul,
    Complex.ofReal_neg,Complex.ofReal_ofNat]
  ring

theorem weight_Z (x : E n) (i : Fin n) :
    partialZ i (fun y => (weight y ^ 2 : ℝ)) x =
      2*(weight x:ℂ) * gradWeight x i := by
  refine (partialZ_ofReal_comp_norm_sq (x := x) (first _) i).trans ?_
  simp only [weight,gradWeight,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat]
  ring

theorem weight_Zb (x : E n) (j : Fin n) :
    partialBar j (fun y => (weight y ^ 2 : ℝ)) x =
      2*(weight x:ℂ) * star (gradWeight x j) := by
  refine (partialBar_ofReal_comp_norm_sq (x := x) (first _) j).trans ?_
  simp only [weight,gradWeight,star_neg,star_star,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_ofNat]
  ring

theorem weight_gradient_bound {A : Mat n} (ha : A.PosDef) (x : E n) :
    (contract A (fun i j => gradWeight x i * star (gradWeight x j))).re ≤
      A.trace.re * ‖x‖^2 := by
  refine (contract_trace ha (rank_one_positive (gradWeight x))).trans_eq ?_
  congr 1
  simp only [gradWeight,star_neg,star_star,neg_mul,mul_neg,neg_neg]
  rw [← Complex.re_sum,sum_star_complexCoord_mul,Complex.ofReal_re]

def localized (u : E n → ℝ) (x : E n) := weight x ^ 2 * S u x

theorem localized_hessian (h : ContDiff ℝ ∞ u) (hp : (complexHessian u x).PosDef)
    (i j : Fin n) :
    complexHessian (localized u) x i j =
      ((weight x:ℂ)^2 * complexHessian (S u) x i j +
        2*(weight x:ℂ) * cross u x (gradWeight x) i j) +
      ((-2*(weight x:ℂ)) * ((1:Mat n) i j * (S u x : ℂ)) +
        2 * ((gradWeight x i * star (gradWeight x j)) * (S u x : ℂ))) := by
  unfold localized
  rw [product_hessian ((weight_smooth n).contDiffAt.pow 2) (smooth_S h hp),
    weight_hessian,weight_Zb,weight_Z,Complex.ofReal_pow]
  unfold cross
  ring

theorem contraction_identity (A : Mat n) : contract A (fun i j => (1:Mat n) i j) = A.trace := by
  simp [contract,Matrix.one_apply,Matrix.trace,Matrix.diag_apply]

theorem contract_localized (h : ContDiff ℝ ∞ u) (hp : (complexHessian u x).PosDef) :
    let A := (complexHessian u x)⁻¹
    let d := gradWeight x
    let p : ℂ := weight x
    complexLaplacian u (localized u) x =
      (p^2 * contract A (fun i j => complexHessian (S u) x i j) +
        (2*p) * contract A (cross u x d) +
        ((-2*p) * (A.trace * (S u x : ℂ)) +
          2 * (contract A (fun i j => d i * star (d j)) * (S u x : ℂ)))).re := by
  dsimp only
  change (contract (complexHessian u x)⁻¹ (fun i j => complexHessian (localized u) x i j)).re = _
  simp_rw [localized_hessian h hp]
  rw [contract_add,contract_add,contract_add,
    contraction_linear,contraction_linear,contraction_linear,contraction_linear,
    contraction_right,contraction_right,contraction_identity]

theorem differential_inequality (h : ContDiff ℝ ∞ u) (hU : IsOpen U)
    (hp : ∀ y ∈ U, (complexHessian u y).PosDef)
    (hd : ∀ y ∈ U, (complexHessian u y).det.re = c) (hx : x ∈ U)
    (hb : ‖x‖ ≤ 1) :
    -(8 * ((complexHessian u x)⁻¹).trace.re * S u x) ≤
      complexLaplacian u (localized u) x := by
  have hs : 0 ≤ S u x := pair_nonneg (hp x hx) _
  let A := (complexHessian u x)⁻¹
  let d := gradWeight x
  have ht : 0 ≤ A.trace.re := (RCLike.nonneg_iff.mp (hp x hx).inv.posSemidef.trace_nonneg).1
  have hd' : (contract A (fun i j => d i * star (d j))).re ≤ A.trace.re :=
    (weight_gradient_bound (hp x hx).inv x).trans
      (mul_le_of_le_one_right ht (pow_le_one₀ (norm_nonneg x) hb))
  have hwt : weight x ≤ 1 := by unfold weight; linarith [sq_nonneg ‖x‖]
  have he₁ := mul_le_mul_of_nonneg_right hd' hs
  have he₂ := mul_le_mul_of_nonneg_right hwt (mul_nonneg ht hs)
  have hest := absorption h hU hp hd hx (weight x) d
  rw [contract_localized h (hp x hx)]
  dsimp only [A,d] at he₁ he₂ hest
  norm_num [Complex.add_re,Complex.mul_re,Complex.mul_im] at he₁ he₂ hest ⊢
  linarith only [hest,he₁,he₂]

end PDEWeak.Calabi
