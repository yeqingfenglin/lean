import KEBall.DirichletLogTraceInequality
import KEBall.ComplexMaximum

/-!
# Matrix calculus for the interior Calabi estimate

Use the real coordinates and Wirtinger normalization of KE-ball.
A matrix field need only be smooth at the points of the calculation.
There is no invertibility assumption outside the open set in question.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open KEBall KEBallProbe Matrix Filter Set
open scoped ComplexOrder ContDiff BigOperators Matrix Matrix.Norms.Elementwise Topology
noncomputable section

namespace PDEWeak.Calabi
variable {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Field (n : ℕ) := E n → Mat n
abbrev Tensor (n : ℕ) := Fin n → Mat n
abbrev Section3 (n : ℕ) := Fin n → Field n

def Smooth (F : Field n) (x : E n) : Prop :=
  ∀ i j, ContDiffAt ℝ ∞ (fun y => F y i j) x

def md (a b : E n) (F : Field n) : Field n :=
  fun x => Matrix.of fun i j => dz a b (fun y => F y i j) x

def Z (i : Fin n) := md (realDirection i) (imagDirection i)
def Zb (i : Fin n) := md (realDirection i) (-imagDirection i)

def invField (F : Field n) : Field n := fun y => (F y)⁻¹

variable {F G : Field n} {x : E n}

theorem Smooth.diff (h : Smooth F x) (i j : Fin n) :
    DifferentiableAt ℝ (fun y => F y i j) x :=
  (h i j).differentiableAt (by simp)

theorem Smooth.md (h : Smooth F x) (a b : E n) :
    Smooth (Calabi.md a b F) x :=
  fun i j => smoothAt_dz (h i j) a b

theorem Smooth.Z (h : Smooth F x) (i : Fin n) :
    Smooth (Calabi.Z i F) x := h.md _ _

theorem Smooth.Zb (h : Smooth F x) (i : Fin n) :
    Smooth (Calabi.Zb i F) x := h.md _ _

theorem Smooth.mul (h : Smooth F x) (g : Smooth G x) :
    Smooth (fun y => F y * G y) x := by
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ => (h i k).mul (g k j)

theorem Smooth.add (h : Smooth F x) (g : Smooth G x) :
    Smooth (fun y => F y + G y) x :=
  fun i j => (h i j).add (g i j)

theorem Smooth.sub (h : Smooth F x) (g : Smooth G x) :
    Smooth (fun y => F y - G y) x :=
  fun i j => (h i j).sub (g i j)

theorem Smooth.adj (h : Smooth F x) :
    Smooth (fun y => (F y)ᴴ) x := by
  intro i j
  exact (starL' ℝ (A := ℂ)).contDiff.contDiffAt.comp x (h j i)

theorem Smooth.trace (h : Smooth F x) :
    ContDiffAt ℝ ∞ (fun y => (F y).trace) x :=
  ContDiffAt.sum (f := fun i y => F y i i) fun i _ => h i i

theorem Smooth.smul {f : E n → ℂ} (h : ContDiffAt ℝ ∞ f x) (g : Smooth G x) :
    Smooth (fun y => f y • G y) x := fun i j => h.mul (g i j)

theorem Smooth.sum {ι : Type} [Fintype ι] {H : ι → Field n} (h : ∀ i, Smooth (H i) x) :
    Smooth (fun y => ∑ i, H i y) x := by
  intro i j
  simp only [Matrix.sum_apply]
  exact ContDiffAt.sum fun k _ => h k i j

theorem smooth_inv (h : ∀ i j, ContDiff ℝ ∞ (fun y => F y i j)) (hp : (F x).PosDef) :
    Smooth (invField F) x := by
  have hd : (F x).det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit)
  have hg (i j : Fin n) : ContDiffOn ℝ ∞ (fun y => F y i j) univ := (h i j).contDiffOn
  intro i j
  simp only [invField,Matrix.inv_def,Matrix.smul_apply,Ring.inverse_eq_inv',smul_eq_mul]
  exact (((matrixField_det_contDiffOn hg).contDiffAt univ_mem).inv hd).mul
    ((matrixField_adjugate_contDiffOn hg i j).contDiffAt univ_mem)

theorem md_congr (h : F =ᶠ[𝓝 x] G) (a b : E n) : md a b F x = md a b G x := by
  ext i j
  exact LogDetAux.dz_congr_of_eventuallyEq
    (h.mono fun y hy => congrArg (fun A : Mat n => A i j) hy) _ _

theorem md_comm (h : Smooth F x) (a b c d : E n) :
    md a b (md c d F) x = md c d (md a b F) x := by
  ext i j
  exact dz_comm_at (h i j) _ _ _ _

theorem md_mul (h : Smooth F x) (g : Smooth G x) (a b : E n) :
    md a b (fun y => F y * G y) x = md a b F x * G x + F x * md a b G x :=
  dirichlet_dz_matrix_mul h.diff g.diff a b

theorem md_inv (h : Smooth F x) (hp : (F x).PosDef) (a b : E n) :
    md a b (invField F) x = -((F x)⁻¹ * md a b F x * (F x)⁻¹) :=
  dirichlet_dz_matrix_inv h.diff
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit)) a b

theorem md_trace (h : Smooth F x) (a b : E n) :
    dz a b (fun y => (F y).trace) x = (md a b F x).trace :=
  dirichlet_dz_matrix_trace h.diff a b

theorem md_smul {f : E n → ℂ} (h : ContDiffAt ℝ ∞ f x) (g : Smooth G x) (a b : E n) :
    md a b (fun y => f y • G y) x =
      (dz a b f x) • G x + f x • md a b G x := by
  ext i j
  exact dz_mul_differentiableAt (h.differentiableAt (by simp)) (g.diff i j) a b

theorem md_sum {ι : Type} [Fintype ι] {H : ι → Field n} (h : ∀ i, Smooth (H i) x)
    (a b : E n) : md a b (fun y => ∑ i, H i y) x = ∑ i, md a b (H i) x := by
  ext i j
  simp only [md, Matrix.of_apply, Matrix.sum_apply]
  exact dz_sum_differentiableAt (fun k => (h k).diff i j) a b

theorem dz_plus {f g : E n → ℂ} (h : ContDiffAt ℝ ∞ f x) (k : ContDiffAt ℝ ∞ g x)
    (a b : E n) :
    dz a b (fun y => f y + g y) x = dz a b f x + dz a b g x := by
  simp only [dz,rd,fderiv_fun_add (h.differentiableAt (by simp)) (k.differentiableAt (by simp)),
    _root_.add_apply]
  ring

theorem dz_minus {f g : E n → ℂ} (h : ContDiffAt ℝ ∞ f x) (k : ContDiffAt ℝ ∞ g x)
    (a b : E n) :
    dz a b (fun y => f y - g y) x = dz a b f x - dz a b g x := by
  simp only [dz,rd,fderiv_fun_sub (h.differentiableAt (by simp)) (k.differentiableAt (by simp)),
    _root_.sub_apply]
  ring

theorem md_add (h : Smooth F x) (g : Smooth G x) (a b : E n) :
    md a b (fun y => F y + G y) x = md a b F x + md a b G x := by
  ext i j
  exact dz_plus (h i j) (g i j) a b

theorem md_sub (h : Smooth F x) (g : Smooth G x) (a b : E n) :
    md a b (fun y => F y - G y) x = md a b F x - md a b G x := by
  ext i j
  exact dz_minus (h i j) (g i j) a b

theorem Z_adj (F : Field n) (i : Fin n) (x : E n) :
    Z i (fun y => (F y)ᴴ) x = (Zb i F x)ᴴ := by
  ext j k
  simpa only [neg_neg] using! dirichlet_dz_star (fun y => F y k j)
    (realDirection i) (-imagDirection i) x

end PDEWeak.Calabi
