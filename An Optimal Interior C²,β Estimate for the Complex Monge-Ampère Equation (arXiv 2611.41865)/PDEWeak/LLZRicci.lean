import PDEWeak.LLZMatrixCalculus

/-!
# The connection and its traced curvature

Write the connection matrices with the covariant index first. This
convention gives Γᵢ = (∂ᵢG) G⁻¹. The sign of curvature is chosen so that
its trace over the differentiation indices, after lowering the last
index, is the complex Hessian of the logarithm of the determinant.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open KEBall KEBallProbe Matrix Filter Set
open scoped ComplexOrder ContDiff BigOperators Matrix Matrix.Norms.Elementwise Topology
noncomputable section

namespace PDEWeak.Calabi
variable {n : ℕ}

def Γ (u : E n → ℝ) (i : Fin n) : Field n :=
  fun x => Z i (complexHessian u) x * (complexHessian u x)⁻¹

def R (u : E n → ℝ) (i j : Fin n) : Field n := Zb j (Γ u i)

def contract {V : Type} [AddCommMonoid V] [Module ℂ V]
    (A : Mat n) (F : Fin n → Fin n → V) : V :=
  ∑ i, ∑ j, A j i • F i j

variable {u : E n → ℝ} {x : E n} {U : Set (E n)}

theorem hess_smooth (h : ContDiff ℝ ∞ u) (i j : Fin n) :
    ContDiff ℝ ∞ (fun x => complexHessian u x i j) :=
  smooth_dz (smooth_dz (Complex.ofRealCLM.contDiff.comp h) (realDirection j) (-imagDirection j))
    (realDirection i) (imagDirection i)

theorem smooth_G (h : ContDiff ℝ ∞ u) (x : E n) : Smooth (complexHessian u) x :=
  fun i j => (hess_smooth h i j).contDiffAt

theorem smooth_A (h : ContDiff ℝ ∞ u) (hp : (complexHessian u x).PosDef) :
    Smooth (invField (complexHessian u)) x := smooth_inv (hess_smooth h) hp

theorem smooth_Γ (h : ContDiff ℝ ∞ u) (hp : (complexHessian u x).PosDef) (i : Fin n) :
    Smooth (Γ u i) x := ((smooth_G h x).Z i).mul (smooth_A h hp)

theorem smooth_R (h : ContDiff ℝ ∞ u) (hp : (complexHessian u x).PosDef) (i j : Fin n) :
    Smooth (R u i j) x := (smooth_Γ h hp i).Zb j

theorem Γ_lower (hp : (complexHessian u x).PosDef) (i : Fin n) :
    Γ u i x * complexHessian u x = Z i (complexHessian u) x := by
  unfold Γ
  rw [mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit),mul_one]

theorem Γ_symm (h : ContDiff ℝ ∞ u) (i j k : Fin n) (x : E n) :
    Γ u i x j k = Γ u j x i k := by
  simp only [Γ,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  exact congrArg (· * _) (partialZ_complexHessian_symm h.contDiffAt j l i)

theorem md_Γ_lower (h : ContDiff ℝ ∞ u) (hp : (complexHessian u x).PosDef)
    (a b : E n) (i : Fin n) :
    md a b (Γ u i) x * complexHessian u x =
      md a b (Z i (complexHessian u)) x - Γ u i x * md a b (complexHessian u) x := by
  have hG := smooth_G h x
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit
  have hmul := md_mul (hG.Z i) (smooth_A h hp) a b
  rw [md_inv hG hp] at hmul
  change md a b (Γ u i) x = _ at hmul
  rw [hmul,add_mul,Matrix.mul_neg,neg_mul,invField,Γ]
  simp only [mul_assoc,Matrix.nonsing_inv_mul _ hu,mul_one,sub_eq_add_neg]

theorem R_symm (h : ContDiff ℝ ∞ u) (i j k l : Fin n) (x : E n) :
    R u i j x k l = R u k j x i l := by
  change partialBar j (fun y => Γ u i y k l) x = partialBar j (fun y => Γ u k y i l) x
  rw [show (fun y => Γ u i y k l) = (fun y => Γ u k y i l) from
    funext (Γ_symm h i k l)]

theorem Zb_symm (h : ContDiff ℝ ∞ u) (j k l : Fin n) (x : E n) :
    Zb j (complexHessian u) x k l = Zb l (complexHessian u) x k j := by
  change partialBar j (fun y => complexHessian u y k l) x =
    partialBar l (fun y => complexHessian u y k j) x
  rw [partialBar_complexHessian_eq_star_partialZ h,
    partialBar_complexHessian_eq_star_partialZ h,partialZ_complexHessian_symm h.contDiffAt l k j]

theorem R_lower_symm (h : ContDiff ℝ ∞ u) (hp : (complexHessian u x).PosDef)
    (i j k l : Fin n) :
    (R u i j x * complexHessian u x) k l = (R u i l x * complexHessian u x) k j := by
  have he (p : Fin n) : R u i p x * complexHessian u x =
      Z i (Zb p (complexHessian u)) x - Γ u i x * Zb p (complexHessian u) x := by
    exact (md_Γ_lower h hp (realDirection p) (-imagDirection p) i).trans
      (congrArg (· - Γ u i x * Zb p (complexHessian u) x) (md_comm (smooth_G h x) _ _ _ _))
  rw [he,he,Matrix.sub_apply,Matrix.sub_apply]
  have heq : Z i (Zb j (complexHessian u)) x k l = Z i (Zb l (complexHessian u)) x k j :=
    congrArg (fun g => partialZ i g x) (funext (Zb_symm h j k l))
  rw [heq,Matrix.mul_apply,Matrix.mul_apply]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun a _ =>
    congrArg (Γ u i x k a * ·) (Zb_symm h j a l x))

theorem R_lower_pair (h : ContDiff ℝ ∞ u) (hp : (complexHessian u x).PosDef)
    (i j k l : Fin n) :
    (R u i j x * complexHessian u x) k l = (R u k l x * complexHessian u x) i j := by
  rw [← R_lower_symm h hp k j i l,Matrix.mul_apply,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun a _ => congrArg (· * complexHessian u x a l)
    (R_symm h i j k a x)

theorem trace_Γ_zero {c : ℝ} (h : ContDiff ℝ ∞ u) (hU : IsOpen U)
    (hp : ∀ y ∈ U, (complexHessian u y).PosDef)
    (hd : ∀ y ∈ U, (complexHessian u y).det.re = c)
    (hx : x ∈ U) (i : Fin n) : (Γ u i x).trace = 0 := by
  have hpos : ∀ᶠ y in 𝓝 x, (complexHessian u y).PosDef := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hp y hy
  have he : (fun y => (Real.log (complexHessian u y).det.re : ℂ)) =ᶠ[𝓝 x]
      (fun _ => (Real.log c : ℂ)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [hd y hy]
  have hh := dirichlet_dz_logdet (smooth_G h x).diff hpos (realDirection i) (imagDirection i)
  rw [LogDetAux.dz_congr_of_eventuallyEq he] at hh
  simp only [dz,rd,fderiv_fun_const,Pi.zero_apply,_root_.zero_apply,
    mul_zero,sub_self] at hh
  unfold Γ
  rw [Matrix.trace_mul_comm]
  exact hh.symm

theorem trace_R_zero {c : ℝ} (h : ContDiff ℝ ∞ u) (hU : IsOpen U)
    (hp : ∀ y ∈ U, (complexHessian u y).PosDef)
    (hd : ∀ y ∈ U, (complexHessian u y).det.re = c)
    (hx : x ∈ U) (i j : Fin n) : (R u i j x).trace = 0 := by
  have he : (fun y => (Γ u i y).trace) =ᶠ[𝓝 x] (fun _ => (0:ℂ)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact trace_Γ_zero h hU hp hd hy i
  have hh := md_trace (smooth_Γ h (hp x hx) i) (realDirection j) (-imagDirection j)
  rw [LogDetAux.dz_congr_of_eventuallyEq he] at hh
  simp only [dz,rd,fderiv_fun_const,Pi.zero_apply,_root_.zero_apply,
    mul_zero,sub_self] at hh
  exact hh.symm

theorem ricci_flat {c : ℝ} (h : ContDiff ℝ ∞ u) (hU : IsOpen U)
    (hp : ∀ y ∈ U, (complexHessian u y).PosDef)
    (hd : ∀ y ∈ U, (complexHessian u y).det.re = c)
    (hx : x ∈ U) :
    contract (complexHessian u x)⁻¹ (fun i j => R u i j x) = 0 := by
  let G := complexHessian u x
  have hunit : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det _).mp (hp x hx).isUnit
  suffices he : contract G⁻¹ (fun i j => R u i j x) * G = 0 by
    have h' := congrArg (· * G⁻¹) he
    rw [mul_assoc,Matrix.mul_nonsing_inv _ hunit,mul_one,zero_mul] at h'
    exact h'
  ext k l
  simp only [contract,Finset.sum_mul,Matrix.smul_mul,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.zero_apply]
  have ht : (R u k l x * G * G⁻¹).trace = 0 := by
    rw [mul_assoc, Matrix.mul_nonsing_inv _ hunit,mul_one]
    exact trace_R_zero h hU hp hd hx k l
  refine Eq.trans ?_ ht
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    (mul_comm _ _).trans (congrArg (· * G⁻¹ j i) (R_lower_pair h (hp x hx) i j k l))

end PDEWeak.Calabi
