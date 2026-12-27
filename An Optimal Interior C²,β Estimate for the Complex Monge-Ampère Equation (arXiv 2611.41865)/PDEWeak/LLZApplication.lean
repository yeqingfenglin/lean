import PDEWeak.LLZEndpoint
import PDEWeak.LLZInitial

/-!
# From local comparison to the two interior estimates

The comparison model is allowed to change with both centre and scale.
The full density exponent follows from the initial gain and the
linearized equation. The lower gradient threshold uses the independent
gradient iteration before this argument.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Metric Laplacian InteriorCMA
open scoped ContDiff
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak

variable {n : ℕ} {α β K m L U : ℝ}
local notation "X" => ComplexModel n

/-- Comparison on small balls for data in the high-exponent range.
The constants precede the choices of solution, centre and radius. -/
def LLZApproximation (o : X) (β : ℝ) : Prop :=
  ∀ η : ℝ, 1-β/((n:ℝ)*(2+β)-1) < η → η < 1 →
  ∀ D m M L U : ℝ, 0 < D → 0 < m → 0 ≤ L → 0 ≤ U →
  ∃ K R : ℝ, 1 ≤ K ∧ 0 < R ∧ ∀ u f : X → ℝ,
    BTSolution ⟨ball o (3/2),isOpen_ball⟩ u f →
    (∀ x ∈ ball o (3/2), |u x| + ‖fderiv ℝ u x‖ ≤ U) →
    GradientBound u (ball o (3/2)) η D →
    (∀ z ∈ ball o (3/2), m ≤ f z ∧ f z ≤ M) →
    (∀ x ∈ ball o (3/2), ∀ y ∈ ball o (3/2), |f x - f y| ≤ L * dist y x ^ β) →
    ∀ p ∈ ball o (9/8), ∀ r : ℝ, 0 < r → r ≤ R →
      ∃ (v : X → ℝ) (c : ℝ) (L : X →L[ℝ] ℝ), ContDiff ℝ ∞ v ∧
        (∀ x ∈ closedBall (0:X) (1/16), |zoom p r u x - v x| ≤ K*r^β) ∧
        (∀ x ∈ closedBall (0:X) (1/16), |v x - (c + L x)| ≤ K*r^(-(β/64))) ∧
        (∀ x ∈ closedBall (0:X) (1/16), |Δ v x - Δ v 0| ≤ K*r^(-(β/64))*‖x‖) ∧
        |Δ v 0| ≤ K*r^(-(β/64))

/-- Li–Li–Zhang, Theorem 1.2, on the two fixed concentric balls. -/
theorem li_li_zhang_of_approx (o : X) (hn : 2 ≤ n) (hβ : 0 < β) (hβ1 : β < 1)
    (approx : LLZApproximation o β) : LiLiZhangInterior o β := by
  intro η hη hη1 D m M L U hD hm hL hU
  obtain ⟨K,R,hK,hR,hmodels⟩ := approx η hη hη1 D m M L U hD hm hL hU
  have hn' : 0 < n := by omega
  obtain ⟨γ,A,hγ,hA,hfirst⟩ := llz_initial o hn' hβ hβ1 hK hR
  obtain ⟨C,hC,hend⟩ := llz_endpoint o hn' hβ hβ1 hγ hm hL hU hA
  refine ⟨C,hC,?_⟩
  intro u f h hsize hgrad hf hh
  have hsub : ball o (9/8) ⊆ ball o (3/2) := ball_subset_ball (by norm_num)
  obtain ⟨hu,hd⟩ := hfirst u (hmodels u f h hsize hgrad hf hh)
  exact hend u f (h.restrict hsub) (fun x hx => hsize x (hsub hx))
    (fun x hx => (hf x (hsub hx)).1) (fun x hx y hy => hh x (hsub hx) y (hsub hy)) hu hd

/-- Theorem 1.1, including the full upper endpoint for the gradient exponent. -/
theorem interior_c2beta_of_approx (o : X)
    (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hK : 0 < K) (hm : 0 < m) (M : ℝ)
    (hL : 0 ≤ L) (hU : 0 ≤ U) (approx : LLZApproximation o β) :
    ∃ C : ℝ, 0 < C ∧ ∀ u f : X → ℝ, BTSolution (interiorBall o) u f →
      (∀ z ∈ ball o 2, |u z| + ‖fderiv ℝ u z‖ ≤ U) →
      GradientBound u (ball o 2) α K →
      (∀ z ∈ ball o 2, m ≤ f z ∧ f z ≤ M) →
      (∀ x ∈ ball o 2, ∀ y ∈ ball o 2, |f x - f y| ≤ L * dist y x ^ β) →
      C2BetaBound u (ball o 1) β C :=
  interior_c2beta_of_li_li_zhang o hn hα hα1 hβ hβ1 hK hm M hL hU
    (li_li_zhang_of_approx o hn hβ hβ1 approx)

end PDEWeak
