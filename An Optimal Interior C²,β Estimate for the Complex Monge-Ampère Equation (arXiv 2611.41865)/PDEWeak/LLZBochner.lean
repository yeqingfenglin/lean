import PDEWeak.LLZCompatibility

/-!
# The contracted Bochner identity

For a solution of the constant density equation the norm square of the
connection has linearized Laplacian equal to the sum of two squares.
The identity is in the original complex coordinates, without choosing
a normal frame for the metric.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open KEBall KEBallProbe Matrix Filter Set
open scoped ComplexOrder ContDiff BigOperators Matrix Matrix.Norms.Elementwise Topology
noncomputable section

namespace PDEWeak.Calabi
variable {n : ℕ}

variable {G A : Mat n} {u : E n → ℝ} {x : E n} {c : ℝ} {U : Set (E n)}

def slice (T : Section3 n) (x : E n) : Tensor n := fun i => T i x

def S (u : E n → ℝ) (x : E n) : ℝ := (sectionPair u (Γ u) (Γ u) x).re

theorem smooth_S (h : ContDiff ℝ ∞ u) (hp : (complexHessian u x).PosDef) :
    ContDiffAt ℝ ∞ (S u) x :=
  Complex.reCLM.contDiff.contDiffAt.comp x
    (smooth_pair h hp (smooth_Γ h hp) (smooth_Γ h hp))

theorem S_complex (hp : (complexHessian u x).PosDef) :
    (S u x : ℂ) = sectionPair u (Γ u) (Γ u) x := by
  have he : star (sectionPair u (Γ u) (Γ u) x) = sectionPair u (Γ u) (Γ u) x :=
    pair_star hp _ _
  exact Complex.conj_eq_iff_re.mp he

theorem S_Z (h : ContDiff ℝ ∞ u) (hU : IsOpen U)
    (hp : ∀ y ∈ U, (complexHessian u y).PosDef) (hx : x ∈ U) (i : Fin n) :
    partialZ i (fun y => (S u y : ℂ)) x =
      sectionPair u (nabla u i (Γ u)) (Γ u) x + sectionPair u (Γ u) (anti i (Γ u)) x := by
  have he : (fun y => (S u y : ℂ)) =ᶠ[𝓝 x] sectionPair u (Γ u) (Γ u) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact S_complex (hp y hy)
  exact (LogDetAux.dz_congr_of_eventuallyEq he _ _).trans
    (Z_pair h (hp x hx) (smooth_Γ h (hp x hx)) (smooth_Γ h (hp x hx)) i)

theorem S_Zb (h : ContDiff ℝ ∞ u) (hU : IsOpen U)
    (hp : ∀ y ∈ U, (complexHessian u y).PosDef) (hx : x ∈ U) (j : Fin n) :
    partialBar j (fun y => (S u y : ℂ)) x =
      sectionPair u (anti j (Γ u)) (Γ u) x + sectionPair u (Γ u) (nabla u j (Γ u)) x := by
  have he : (fun y => (S u y : ℂ)) =ᶠ[𝓝 x] sectionPair u (Γ u) (Γ u) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact S_complex (hp y hy)
  exact (LogDetAux.dz_congr_of_eventuallyEq he _ _).trans
    (Zb_pair h hU hp hx (smooth_Γ h (hp x hx)) (smooth_Γ h (hp x hx)) j)

theorem S_hess (h : ContDiff ℝ ∞ u) (hU : IsOpen U)
    (hp : ∀ y ∈ U, (complexHessian u y).PosDef) (hx : x ∈ U) (i j : Fin n) :
    complexHessian (S u) x i j =
      sectionPair u (nabla u i (anti j (Γ u))) (Γ u) x +
      sectionPair u (anti j (Γ u)) (anti i (Γ u)) x +
      (sectionPair u (nabla u i (Γ u)) (nabla u j (Γ u)) x +
      sectionPair u (Γ u) (anti i (nabla u j (Γ u))) x) := by
  have he : partialBar j (fun y => (S u y : ℂ)) =ᶠ[𝓝 x] (fun y =>
      sectionPair u (anti j (Γ u)) (Γ u) y + sectionPair u (Γ u) (nabla u j (Γ u)) y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact S_Zb h hU hp hy j
  have hp' := hp x hx
  have hg := smooth_Γ h hp'
  have hb := smooth_anti hg j
  have hn := smooth_nabla h hp' hg j
  refine (LogDetAux.dz_congr_of_eventuallyEq he (realDirection i) (imagDirection i)).trans ?_
  rw [dz_plus (smooth_pair h hp' hb hg) (smooth_pair h hp' hg hn)]
  exact congrArg₂ (· + ·) (Z_pair h hp' hb hg i) (Z_pair h hp' hg hn i)

theorem pair_contract_zero (A G : Mat n) (T : Fin n → Fin n → Tensor n)
    (h : ∀ k, contract A (fun i j => T i j k) = 0) (V : Tensor n) :
    contract A (fun i j => pair G (T i j) V) = 0 := by
  have he : (∑ i, ∑ j, A j i • T i j) = 0 := by
    funext k
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply]
    exact h k
  have hd := congrArg (fun W => pair G W V) he
  simp only [pair_sum,pair_smul,pair_zero] at hd
  exact hd

theorem pair_contract_swap (ha : A.IsHermitian) (hg : G.PosDef)
    (T : Fin n → Fin n → Tensor n) (V : Tensor n) :
    contract A (fun i j => pair G V (T j i)) =
      star (contract A (fun i j => pair G (T i j) V)) := by
  have he (i j : Fin n) : star (A j i) = A i j := congrArg (fun M : Mat n => M i j) ha.eq
  simp only [contract,smul_eq_mul,star_sum,star_mul,pair_star hg,he]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem bochner (h : ContDiff ℝ ∞ u) (hU : IsOpen U)
    (hp : ∀ y ∈ U, (complexHessian u y).PosDef)
    (hd : ∀ y ∈ U, (complexHessian u y).det.re = c) (hx : x ∈ U) :
    contract (complexHessian u x)⁻¹ (fun i j => complexHessian (S u) x i j) =
      contract (complexHessian u x)⁻¹
        (fun i j => sectionPair u (anti j (Γ u)) (anti i (Γ u)) x) +
      contract (complexHessian u x)⁻¹
        (fun i j => sectionPair u (nabla u i (Γ u)) (nabla u j (Γ u)) x) := by
  let A := (complexHessian u x)⁻¹
  let G := complexHessian u x
  have hl : contract A (fun i j =>
      sectionPair u (nabla u i (anti j (Γ u))) (Γ u) x) = 0 :=
    pair_contract_zero A G (fun i j => slice (nabla u i (anti j (Γ u))) x)
      (lap_Γ h hU hp hd hx) (slice (Γ u) x)
  have hr : contract A (fun i j =>
      sectionPair u (Γ u) (anti i (nabla u j (Γ u))) x) = 0 := by
    refine (pair_contract_swap (hp x hx).inv.isHermitian (hp x hx)
      (fun i j => slice (anti j (nabla u i (Γ u))) x) (slice (Γ u) x)).trans ?_
    exact (congrArg star (pair_contract_zero A G (fun i j => slice (anti j (nabla u i (Γ u))) x)
      (lap_Γ_rev h hU hp hd hx) (slice (Γ u) x))).trans (star_zero ℂ)
  simp only [S_hess h hU hp hx,contract_add,show A = (complexHessian u x)⁻¹ from rfl] at *
  rw [hl,hr,zero_add,add_zero]

end PDEWeak.Calabi
