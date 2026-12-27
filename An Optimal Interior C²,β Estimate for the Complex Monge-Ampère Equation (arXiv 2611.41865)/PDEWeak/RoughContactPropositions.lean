import PDEWeak.RoughContactExtension
import PDEWeak.RoughContactDependence

/-!
# Propositions 4.1 and 4.2 on open balls

The first estimate isolates the power of the initial gradient
seminorm. The second estimate is uniform over all interior charts.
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

/-- Proposition 4.1, including the dependence of the constant on K.
The factor C is chosen before the bound on the initial gradient. -/
theorem proposition_4_1 (hn : 2 ≤ n)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1) (hm : 0 < m)
    (hL : 0 ≤ L) (M : ℝ) (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ) (o : X) (u f : X → ℝ),
      BTSolution (interiorBall o) u f → GradientBound u (ball o 2) α K →
      IntegrableOn f (ball o 2) volume →
      (∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z) → Lower o (root f) L →
      (⨍ z in ball o 2, root f z) ≤ M → ∀ t, 0 < t → t ≤ 1/2 →
      error u (green u) t o ≤ θ * sSup (error u (green u) t '' ball o 1) +
        ((max 1 ((n:ℝ)*K))^(2*((n:ℝ)-1)^2/(2-(n:ℝ)*(1-α))) * C)*t^2 := by
  let _ : NeZero n := ⟨by omega⟩
  let I := volume.real (ball (0:X) 2)*M
  let G := max 1 (rootUpper n (1/2) L I)
  let D := Rough.correction n L
  have hD := Rough.correction_nonneg n hL
  have hG : 0 < G := zero_lt_one.trans_le (le_max_left _ _)
  have hκ : 0 < min 1 (m^n) := by positivity
  refine ⟨cost n (1-α) m G D 1 (min 1 (m^n)) θ,?_,?_⟩
  · simpa using (bounds hn hα hα1 hm hG hD le_rfl).cost_pos hθ
  intro K o u f hs grad hf hflo hl hav t ht ht'
  have hpos := alpha_positive hn hα
  obtain ⟨v,hv,he⟩ := extend hpos grad
  have s := prepare hv hn hpos hm hL (hs.congr_potential he)
    (gradient_congr isOpen_ball he grad) hf hflo hl (mass_of_mean hav)
  have hK := le_max_left 1 ((n:ℝ)*K)
  have P := bounds hn hα hα1 hm hG hD hK
  have heq := error_eq he ht ht'
  rw [heq (mem_closedBall_self zero_le_one), (heq.mono ball_subset_closedBall).image_eq]
  have hc := (P.scales s.laws s.grad s.estimate).cont t ht ht'
  apply (P.unit s.laws s.grad s.estimate s.floor hθ hθ' ht ht'
    (le_open_sup one_pos hc)).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (cost_power hn P.parameters.nonneg P.parameters.gap hK hκ hθ) (sq_nonneg t))

/-- Proposition 4.2, with the open-ball supremum and the endpoint t = 1/2. -/
theorem proposition_4_2 (hn : 2 ≤ n)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1) (K : ℝ) (hm : 0 < m)
    (hL : 0 ≤ L) (M : ℝ) (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (o : X) (u f : X → ℝ),
      BTSolution (interiorBall o) u f → GradientBound u (ball o 2) α K →
      IntegrableOn f (ball o 2) volume →
      (∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z) → Lower o (root f) L →
      (⨍ z in ball o 2, root f z) ≤ M → ∀ p r, 0 < r → r ≤ 1 →
      closedBall p r ⊆ ball o 1 → ∀ t, 0 < t → t ≤ 1/2 →
      error u (green u) t p ≤ θ * sSup (error u (green u) t '' ball p r) +
        C*r^(-gamma n (1-α))*t^2 := by
  let _ : NeZero n := ⟨by omega⟩
  let I := volume.real (ball (0:X) 2)*M
  have P := bounds hn hα hα1 hm
    (zero_lt_one.trans_le (le_max_left 1 (rootUpper n (1/2) L I)))
    (Rough.correction_nonneg n hL) (le_max_left 1 ((n:ℝ)*K))
  refine ⟨_,P.localCost_pos hθ,?_⟩
  intro o u f hs grad hf hflo hl hav p r hr hr' hi t ht ht'
  have hpos := alpha_positive hn hα
  obtain ⟨v,hv,he⟩ := extend hpos grad
  have s := prepare hv hn hpos hm hL (hs.congr_potential he)
    (gradient_congr isOpen_ball he grad) hf hflo hl (mass_of_mean hav)
  have heq := (error_eq he ht ht').mono (hi.trans ball_subset_closedBall)
  rw [heq (mem_closedBall_self hr.le), (heq.mono ball_subset_closedBall).image_eq]
  have hc := ((P.scales s.laws s.grad s.estimate).cont t ht ht').mono
    (hi.trans ball_subset_closedBall)
  exact (P.rescale s hθ hθ' ht ht' hr hr' (hi (mem_closedBall_self hr.le))
    (le_open_sup hr hc)).trans_eq (by ring)

end PDEWeak.RoughContact
