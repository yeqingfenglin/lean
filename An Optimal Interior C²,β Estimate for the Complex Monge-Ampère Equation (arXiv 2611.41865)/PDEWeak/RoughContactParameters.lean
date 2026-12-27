import PDEWeak.RoughCofactor
import PDEWeak.RoughContactRadius

/-!
# Uniform parameters for the inverse trace argument

The coefficient of the small eigenvalue bound may be decreased to
at most one. Under a dilation of factor a, the gradient scale is
multiplied by a^(-δ) and the floor coefficient by a^((n-1)δ).
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Filter Metric Set MeasureTheory InteriorCMA InteriorCMA.Density
open scoped Topology ComplexOrder ContDiff MatrixOrder ENNReal
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian complexHessian_add complexHessian_smul)
noncomputable section
namespace PDEWeak.RoughContact
variable {n : ℕ} {o x p : ComplexModel n} {u f g : ComplexModel n → ℝ}
  {a b c h t r m K κ θ M G D L I α δ A : ℝ}
local notation "X" => ComplexModel n

structure Bounds (n : ℕ) (α m G D K κ : ℝ) : Prop where
  dim : 2 ≤ n
  threshold : 1-2/(n:ℝ) < α
  exponent : α ≤ 1
  pos : 0 < m
  upper : 0 < G
  source : 0 ≤ D
  size : 1 ≤ K
  floor_pos : 0 < κ
  floor_le : κ ≤ 1
  floor_scale : κ ≤ m^n/K^(n-1)

/-- With a gradient bound of size V, use K = max 1 (n V). This choice
is independent of the upper bound on the root and the source. -/
theorem bounds (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hm : 0 < m) (hG : 0 < G) (hD : 0 ≤ D) (hK : 1 ≤ K) :
    Bounds n α m G D K (min 1 (m^n) * (K^(n-1))⁻¹) := by
  have hK' := zero_lt_one.trans_le hK
  refine ⟨hn,hα,hα1,hm,hG,hD,hK,by positivity,?_,?_⟩
  · exact mul_le_one₀ (min_le_left _ _) (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ hK))
  · rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)

theorem Bounds.parameters (P : Bounds n α m G D K κ) :
    Parameters n (1-α) K κ m :=
  Parameters.of_alpha P.dim P.threshold P.exponent (zero_lt_one.trans_le P.size)
    P.floor_pos P.pos

theorem Bounds.dilate (P : Bounds n α m G D K κ) (ha : 0 < a) (ha1 : a ≤ 1) :
    Bounds n α m G D (a^(-(1-α))*K) (κ*a^(((n:ℝ)-1)*(1-α))) := by
  have hδ := P.parameters.nonneg
  have hκ := P.floor_pos
  have hK := P.parameters.Kpos
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by have := P.dim; omega)
  have hd : 1 ≤ a^(-(1-α)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
    ha ha1 (neg_nonpos.mpr hδ)
  have hs : K ≤ a^(-(1-α))*K := le_mul_of_one_le_left hK.le hd
  have hb : 0 ≤ ((n:ℝ)-1)*(1-α) := mul_nonneg (sub_nonneg.mpr hn) hδ
  refine ⟨P.dim,P.threshold,P.exponent,P.pos,P.upper,P.source,P.size.trans hs,
    by positivity,
    (mul_le_of_le_one_right hκ.le (Real.rpow_le_one ha.le ha1 hb)).trans P.floor_le,?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right P.floor_scale (by positivity))
  have he : a^(((n:ℝ)-1)*(1-α)) = (a^(1-α))^(n-1) := by
    rw [← Real.rpow_mul_natCast ha.le,Nat.cast_sub (show 1 ≤ n from by have := P.dim; omega),
      Nat.cast_one,mul_comm]
  rw [he, Real.rpow_neg ha.le]
  simp only [mul_pow, inv_pow, div_eq_mul_inv, mul_inv, inv_inv]
  exact le_of_eq (by ring)

end PDEWeak.RoughContact
