import PDEWeak.LLZPair

/-!
# Metric compatibility in fixed coordinates

Differentiate the three metric factors in the Hermitian pairing. The
two inverse factors contribute a connection on each covariant index.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open KEBall KEBallProbe Matrix Filter Set
open scoped ComplexOrder ContDiff BigOperators Matrix Matrix.Norms.Elementwise Topology
noncomputable section

namespace PDEWeak.Calabi
variable {n : ℕ}

variable {u : E n → ℝ} {x : E n} {B C : Field n} {T V : Section3 n}

theorem smooth_gram (h : ContDiff ℝ ∞ u) (hp : (complexHessian u x).PosDef)
    (g : Smooth B x) (k : Smooth C x) :
    ContDiffAt ℝ ∞ (fun y => gram (complexHessian u y) (B y) (C y)) x :=
  (((smooth_A h hp).mul g).mul (smooth_G h x) |>.mul k.adj).trace

theorem smooth_pair (h : ContDiff ℝ ∞ u) (hp : (complexHessian u x).PosDef)
    (g : ∀ i, Smooth (T i) x) (k : ∀ i, Smooth (V i) x) :
    ContDiffAt ℝ ∞ (sectionPair u T V) x := by
  unfold sectionPair pair contract
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (smooth_A h hp j i).mul (smooth_gram h hp (g i) (k j))

theorem Z_gram (h : ContDiff ℝ ∞ u) (hp : (complexHessian u x).PosDef)
    (g : Smooth B x) (k : Smooth C x) (i : Fin n) :
    partialZ i (fun y => gram (complexHessian u y) (B y) (C y)) x =
      gram (complexHessian u x) (Z i B x - (Γ u i x * B x - B x * Γ u i x)) (C x) +
      gram (complexHessian u x) (B x) (Zb i C x) := by
  let G := complexHessian u
  let A := invField G
  have hA : Smooth A x := smooth_A h hp
  have hG : Smooth G x := smooth_G h x
  change dz (realDirection i) (imagDirection i)
    (fun y => (A y * B y * G y * (C y)ᴴ).trace) x = _
  rw [md_trace (((hA.mul g).mul hG).mul k.adj),md_mul ((hA.mul g).mul hG) k.adj,
    md_mul (hA.mul g) hG,md_mul hA g]

  have hZ : md (realDirection i) (imagDirection i) A x = -(A x * Γ u i x) :=
    Z_inv h hp i
  have he : md (realDirection i) (imagDirection i) G x = Γ u i x * G x :=
    (Γ_lower hp i).symm
  have hadj : md (realDirection i) (imagDirection i) (fun y => (C y)ᴴ) x = (Zb i C x)ᴴ :=
    Z_adj C i x
  rw [hZ,he,hadj,Matrix.trace_add]
  congr 1
  unfold gram
  apply congrArg Matrix.trace
  change ((-(A x * Γ u i x) * B x + A x * Z i B x) * G x +
    A x * B x * (Γ u i x * G x)) * (C x)ᴴ =
    A x * (Z i B x - (Γ u i x * B x - B x * Γ u i x)) * G x * (C x)ᴴ
  simp only [Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,neg_mul,
    mul_assoc]
  abel

theorem dz_contract {F : Field n} {H : Fin n → Fin n → E n → ℂ}
    (h : Smooth F x) (g : ∀ i j, ContDiffAt ℝ ∞ (H i j) x) (a b : E n) :
    dz a b (fun y => contract (F y) (fun i j => H i j y)) x =
      contract (md a b F x) (fun i j => H i j x) +
      contract (F x) (fun i j => dz a b (H i j) x) := by
  have hg (i j : Fin n) : DifferentiableAt ℝ (fun y => F y j i * H i j y) x :=
    (h.diff j i).fun_mul ((g i j).differentiableAt (by simp))
  simp only [contract,smul_eq_mul]
  rw [dz_sum_differentiableAt (fun i => DifferentiableAt.fun_sum (fun j _ => hg i j)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dz_sum_differentiableAt (hg i),← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => dz_mul_differentiableAt (h.diff j i)
    ((g i j).differentiableAt (by simp)) a b

theorem Z_pair (h : ContDiff ℝ ∞ u) (hp : (complexHessian u x).PosDef)
    (g : ∀ i, Smooth (T i) x) (k : ∀ i, Smooth (V i) x) (i : Fin n) :
    partialZ i (sectionPair u T V) x =
      sectionPair u (nabla u i T) V x + sectionPair u T (anti i V) x := by
  let G := complexHessian u x
  let H (p q : Fin n) (y : E n) := gram (complexHessian u y) (T p y) (V q y)
  have hh (p q : Fin n) : ContDiffAt ℝ ∞ (H p q) x := smooth_gram h hp (g p) (k q)
  have hd := dz_contract (smooth_A h hp) hh (realDirection i) (imagDirection i)
  change partialZ i (sectionPair u T V) x =
    contract (Z i (invField (complexHessian u)) x) (fun p q => H p q x) +
    contract G⁻¹ (fun p q => partialZ i (H p q) x) at hd
  have hn (A : Mat n) (F : Fin n → Fin n → ℂ) :
      contract (-A) F = -contract A F := by
    simp only [contract,Matrix.neg_apply,neg_smul,Finset.sum_neg_distrib]
  rw [hd,Z_inv h hp,hn,contract_reindex]
  simp only [H,Z_gram h hp (g _) (k _),contract_add]
  unfold sectionPair pair nabla action anti
  simp only [← sub_sub, gram_sub,gram_sum,gram_smul,contract_sub,smul_eq_mul]
  unfold G
  abel

theorem Zb_pair {U : Set (E n)} (h : ContDiff ℝ ∞ u) (hU : IsOpen U)
    (hp : ∀ y ∈ U, (complexHessian u y).PosDef) (hx : x ∈ U)
    (g : ∀ i, Smooth (T i) x) (k : ∀ i, Smooth (V i) x) (j : Fin n) :
    partialBar j (sectionPair u T V) x =
      sectionPair u (anti j T) V x + sectionPair u T (nabla u j V) x := by
  have he : sectionPair u T V =ᶠ[𝓝 x] (fun y => star (sectionPair u V T y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (pair_star (hp y hy) _ _).symm
  have hd := LogDetAux.dz_congr_of_eventuallyEq he (realDirection j) (-imagDirection j)
  rw [dirichlet_dz_star] at hd
  change partialBar j (sectionPair u T V) x = star (partialZ j (sectionPair u V T) x) at hd
  rw [hd,Z_pair h (hp x hx) k g,star_add,add_comm]
  exact congrArg₂ (· + ·) (pair_star (hp x hx) _ _) (pair_star (hp x hx) _ _)

end PDEWeak.Calabi
