import PDEWeak.LLZRicci

/-!
# The contracted derivatives of the connection

The flat background and constant determinant give two homogeneous
identities, one for each ordering of the covariant derivatives. All
indices are in the fixed complex coordinate system of the ambient ball.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open KEBall KEBallProbe Matrix Filter Set
open scoped ComplexOrder ContDiff BigOperators Matrix Matrix.Norms.Elementwise Topology
noncomputable section

namespace PDEWeak.Calabi
variable {n : ℕ}

/-- Action on the two lower indices and the one upper index. -/
def action (B : Mat n) (T : Tensor n) (k : Fin n) : Mat n :=
  B * T k - T k * B + ∑ l, B k l • T l

def nabla (u : E n → ℝ) (i : Fin n) (T : Section3 n) (k : Fin n) : Field n :=
  fun x => Z i (T k) x - action (Γ u i x) (fun l => T l x) k

def anti (j : Fin n) (T : Section3 n) (k : Fin n) : Field n := Zb j (T k)

variable {u : E n → ℝ} {x : E n} {U : Set (E n)} {T : Section3 n}

theorem smooth_action {B : Field n} (h : Smooth B x) (g : ∀ i, Smooth (T i) x)
    (k : Fin n) : Smooth (fun y => action (B y) (fun l => T l y) k) x :=
  ((h.mul (g k)).sub ((g k).mul h)).add
    (Smooth.sum (H := fun l y => B y k l • T l y) (fun l => Smooth.smul (h k l) (g l)))

theorem smooth_nabla (h : ContDiff ℝ ∞ u) (hp : (complexHessian u x).PosDef)
    (g : ∀ i, Smooth (T i) x) (i k : Fin n) : Smooth (nabla u i T k) x :=
  ((g k).Z i).sub (smooth_action (smooth_Γ h hp i) g k)

theorem smooth_anti (g : ∀ i, Smooth (T i) x) (j k : Fin n) :
    Smooth (anti j T k) x := (g k).Zb j

theorem md_action {B : Field n} (h : Smooth B x) (g : ∀ i, Smooth (T i) x)
    (k : Fin n) (a b : E n) :
    md a b (fun y => action (B y) (fun l => T l y) k) x =
      action (md a b B x) (fun l => T l x) k +
      action (B x) (fun l => md a b (T l) x) k := by
  unfold action
  have hs (l : Fin n) : Smooth (fun y => B y k l • T l y) x := Smooth.smul (h k l) (g l)
  rw [md_add ((h.mul (g k)).sub ((g k).mul h)) (Smooth.sum hs),
    md_sub (h.mul (g k)) ((g k).mul h),md_mul h (g k),md_mul (g k) h,md_sum hs]
  simp_rw [show ∀ l, md a b (fun y => B y k l • T l y) x =
    md a b B x k l • T l x + B x k l • md a b (T l) x from
      fun l => md_smul (h k l) (g l) a b]
  rw [Finset.sum_add_distrib]
  abel

theorem commute (h : ContDiff ℝ ∞ u) (hp : (complexHessian u x).PosDef)
    (g : ∀ i, Smooth (T i) x) (i j k : Fin n) :
    anti j (nabla u i T) k x =
      nabla u i (anti j T) k x - action (R u i j x) (fun l => T l x) k := by
  unfold anti nabla
  rw [Zb,md_sub ((g k).Z i) (smooth_action (smooth_Γ h hp i) g k),
    md_action (smooth_Γ h hp i) g k,Z,md_comm (g k)]
  change Z i (Zb j (T k)) x -
      (action (R u i j x) (fun l => T l x) k +
        action (Γ u i x) (fun l => Zb j (T l) x) k) = _
  rw [add_comm,← sub_sub]
  rfl

theorem Γ_holomorphic_comm (h : ContDiff ℝ ∞ u) (hp : (complexHessian u x).PosDef)
    (i k : Fin n) :
    Z i (Γ u k) x =
      Z k (Γ u i) x + (Γ u i x * Γ u k x - Γ u k x * Γ u i x) := by
  apply hp.isUnit.mul_right_cancel
  rw [add_mul,sub_mul,mul_assoc,mul_assoc,Γ_lower hp,Γ_lower hp]
  have he (p q : Fin n) := md_Γ_lower h hp (realDirection p) (imagDirection p) q
  unfold Z
  rw [he,he]
  simp only [Z,md_comm (smooth_G h x) (realDirection i) (imagDirection i)
    (realDirection k) (imagDirection k)]
  abel

theorem bianchi (h : ContDiff ℝ ∞ u) (hU : IsOpen U)
    (hp : ∀ y ∈ U, (complexHessian u y).PosDef)
    (hx : x ∈ U) (i j k : Fin n) :
    nabla u i (anti j (Γ u)) k x =
      Z k (R u i j) x -
      (Γ u k x * R u i j x - R u i j x * Γ u k x) -
      ∑ l, Γ u k x i l • R u l j x := by
  have hg := smooth_Γ h (hp x hx)
  have he : Z i (Γ u k) =ᶠ[𝓝 x] (fun y =>
      Z k (Γ u i) y + (Γ u i y * Γ u k y - Γ u k y * Γ u i y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact Γ_holomorphic_comm h (hp y hy) i k
  have hd := md_congr he (realDirection j) (-imagDirection j)
  rw [md_add ((hg i).Z k) (((hg i).mul (hg k)).sub ((hg k).mul (hg i))),
    md_sub ((hg i).mul (hg k)) ((hg k).mul (hg i)),md_mul (hg i) (hg k),
    md_mul (hg k) (hg i),Z,Z,md_comm (hg k),md_comm (hg i)] at hd
  change Z i (R u k j) x = Z k (R u i j) x +
    (R u i j x * Γ u k x + Γ u i x * R u k j x -
      (R u k j x * Γ u i x + Γ u k x * R u i j x)) at hd
  change Z i (R u k j) x - (Γ u i x * R u k j x - R u k j x * Γ u i x +
    ∑ l, Γ u i x k l • R u l j x) = _
  rw [hd,show (∑ l, Γ u i x k l • R u l j x) =
    ∑ l, Γ u k x i l • R u l j x by
      exact Finset.sum_congr rfl fun l _ => congrArg (· • R u l j x) (Γ_symm h i k l x)]
  abel

end PDEWeak.Calabi
