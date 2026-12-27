import PDEWeak.LLZConnection

/-!
# The rough Laplacian of the connection

Contract the two versions of the covariant derivative identity. After
differentiating the Ricci contraction the terms involving derivatives
of the inverse metric cancel exactly.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open KEBall KEBallProbe Matrix Filter Set
open scoped ComplexOrder ContDiff BigOperators Matrix Matrix.Norms.Elementwise Topology
noncomputable section

namespace PDEWeak.Calabi
variable {n : ℕ}

section Algebra

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem contract_add (A : Mat n) (F H : Fin n → Fin n → V) :
    contract A (fun i j => F i j + H i j) = contract A F + contract A H := by
  simp only [contract,smul_add,Finset.sum_add_distrib]

theorem contract_sub (A : Mat n) (F H : Fin n → Fin n → V) :
    contract A (fun i j => F i j - H i j) = contract A F - contract A H := by
  simp only [contract,smul_sub,Finset.sum_sub_distrib]

theorem contract_reindex (A B : Mat n) (F : Fin n → Fin n → V) :
    contract (A*B) F = contract A (fun i j => ∑ l, B i l • F l j) := by
  simp only [contract, Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm (f := fun i j => ∑ l, (A j l * B l i) • F i j),
    Finset.sum_comm (f := fun i j => ∑ l, (A j i * B i l) • F l j)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem contract_mul_comm (A B : Mat n) (F : Fin n → Fin n → Mat n) :
    contract A (fun i j => B * F i j - F i j * B) =
      B * contract A F - contract A F * B := by
  simp only [contract,Finset.sum_mul,Finset.mul_sum,Matrix.mul_smul,Matrix.smul_mul,
    smul_sub,Finset.sum_sub_distrib]

theorem contract_action (A : Mat n) (F : Fin n → Fin n → Mat n) (T : Tensor n) (k : Fin n) :
    contract A (fun i j => action (F i j) T k) = action (contract A F) T k := by
  unfold action
  simp only [contract,Finset.sum_mul,Finset.mul_sum,Matrix.mul_smul,Matrix.smul_mul,
    smul_add,smul_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib, Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Finset.sum_smul,Finset.smul_sum,smul_smul]
  congr 1
  rw [Finset.sum_comm (f := fun l i => ∑ j, (A j i * F i j k l) • T l)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

end Algebra

variable {u : E n → ℝ} {x : E n} {U : Set (E n)} {c : ℝ}

theorem Z_inv (h : ContDiff ℝ ∞ u) (hp : (complexHessian u x).PosDef) (k : Fin n) :
    Z k (invField (complexHessian u)) x = -((complexHessian u x)⁻¹ * Γ u k x) := by
  rw [Z,md_inv (smooth_G h x) hp,mul_assoc]
  rfl

theorem md_contract {B : Field n} {H : Fin n → Fin n → Field n}
    (h : Smooth B x) (g : ∀ i j, Smooth (H i j) x) (a b : E n) :
    md a b (fun y => contract (B y) (fun i j => H i j y)) x =
      contract (md a b B x) (fun i j => H i j x) +
      contract (B x) (fun i j => md a b (H i j) x) := by
  have hg (i j : Fin n) : Smooth (fun y => B y j i • H i j y) x :=
    Smooth.smul (h j i) (g i j)
  unfold contract
  rw [md_sum (fun i => Smooth.sum (hg i)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [md_sum (hg i),← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => md_smul (h j i) (g i j) a b

theorem differential_ricci (h : ContDiff ℝ ∞ u) (hU : IsOpen U)
    (hp : ∀ y ∈ U, (complexHessian u y).PosDef)
    (hd : ∀ y ∈ U, (complexHessian u y).det.re = c)
    (hx : x ∈ U) (k : Fin n) :
    contract (complexHessian u x)⁻¹ (fun i j => Z k (R u i j) x) =
      contract ((complexHessian u x)⁻¹ * Γ u k x) (fun i j => R u i j x) := by
  have he : (fun y => contract (invField (complexHessian u) y) (fun i j => R u i j y))
      =ᶠ[𝓝 x] (fun _ => (0 : Mat n)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ricci_flat h hU hp hd hy
  have hz : md (realDirection k) (imagDirection k) (fun _ => (0 : Mat n)) x = 0 := by
    ext i j
    simp only [md,Matrix.of_apply,Matrix.zero_apply,dz,rd,fderiv_fun_const,Pi.zero_apply,
      _root_.zero_apply,mul_zero,sub_self]
  have h' := md_congr he (realDirection k) (imagDirection k)
  rw [hz,md_contract (smooth_A h (hp x hx)) (smooth_R h (hp x hx))] at h'
  change contract (Z k (invField (complexHessian u)) x) _ +
    contract (complexHessian u x)⁻¹ (fun i j => Z k (R u i j) x) = 0 at h'
  rw [Z_inv h (hp x hx)] at h'
  have hn (A : Mat n) (H : Fin n → Fin n → Mat n) :
      contract (-A) H = -contract A H := by
    simp only [contract,Matrix.neg_apply,neg_smul,Finset.sum_neg_distrib]
  rw [hn,neg_add_eq_zero] at h'
  exact h'.symm

theorem lap_Γ (h : ContDiff ℝ ∞ u) (hU : IsOpen U)
    (hp : ∀ y ∈ U, (complexHessian u y).PosDef)
    (hd : ∀ y ∈ U, (complexHessian u y).det.re = c)
    (hx : x ∈ U) (k : Fin n) :
    contract (complexHessian u x)⁻¹ (fun i j => nabla u i (anti j (Γ u)) k x) = 0 := by
  simp_rw [bianchi h hU hp hx]
  rw [contract_sub,contract_sub,contract_mul_comm,ricci_flat h hU hp hd hx,
    differential_ricci h hU hp hd hx,contract_reindex]
  simp only [mul_zero,zero_mul,sub_zero,sub_self]

theorem lap_Γ_rev (h : ContDiff ℝ ∞ u) (hU : IsOpen U)
    (hp : ∀ y ∈ U, (complexHessian u y).PosDef)
    (hd : ∀ y ∈ U, (complexHessian u y).det.re = c)
    (hx : x ∈ U) (k : Fin n) :
    contract (complexHessian u x)⁻¹ (fun i j => anti j (nabla u i (Γ u)) k x) = 0 := by
  simp_rw [commute h (hp x hx) (smooth_Γ h (hp x hx))]
  rw [contract_sub,lap_Γ h hU hp hd hx,contract_action,ricci_flat h hU hp hd hx]
  simp [action]

end PDEWeak.Calabi
