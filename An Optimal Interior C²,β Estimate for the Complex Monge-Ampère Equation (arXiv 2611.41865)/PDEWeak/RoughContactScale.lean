import PDEWeak.RoughContactUnit
import InteriorCMA.Interior

/-!
# Cost of the contact estimate on a smaller ball

The gradient bound and the spectral floor scale in opposite directions.
The inverse trace has exponent γ, which also controls larger radii.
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

theorem Bounds.delta_le_gamma (P : Bounds n α m G D K κ) :
    1-α ≤ gamma n (1-α) := gamma_ge P.dim P.parameters.nonneg P.parameters.gap

theorem Bounds.gamma_nonneg (P : Bounds n α m G D K κ) :
    0 ≤ gamma n (1-α) := P.parameters.nonneg.trans P.delta_le_gamma

theorem Bounds.cost_dilate (P : Bounds n α m G D K κ)
    (hθ : 0 < θ) (ha : 0 < a) (ha1 : a ≤ 1) :
    cost n (1-α) m G D (a^(-(1-α))*K) (κ*a^(((n:ℝ)-1)*(1-α))) θ ≤
      a^(-gamma n (1-α)) * cost n (1-α) m G D K κ θ := by
  obtain ⟨hc,hb⟩ := scaled_cost P.dim P.parameters.nonneg P.parameters.gap
    P.parameters.Kpos P.floor_pos hθ ha ha1
  have he : 1 ≤ a^(-gamma n (1-α)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ha ha1 (neg_nonpos.mpr P.gamma_nonneg)
  unfold cost
  rw [hb]
  linarith only [hc,he]

theorem Bounds.small (P : Bounds n α m G D K κ)
    (grad : GradientBound u (ball o 2) α (K/(n:ℝ)))
    (ha : 0 < a) (ha2 : a ≤ 1/2) (hp : p ∈ ball o 1)
    (laws : GreenLaws 0 (zoom p a u) (pull p a g))
    (root : RootBound 0 (pull p a g) m G 2 D)
    (hfloor : ∀ x ∈ closedBall (0 : X) 1, m ≤ pull p a g x)
    (hθ : 0 < θ) (hθ1 : θ < 1) (ht : 0 < t) (ht1 : t ≤ a/2)
    (hM : ∀ z ∈ closedBall p (2*a), error u (green u) t z ≤ M) :
    error u (green u) t p ≤ θ*M + a^(-gamma n (1-α)) * cost n (1-α) m G D K κ θ * t^2 := by
  have ha1 : a ≤ 1 := by linarith
  have hp' : p ∈ ball o (2-2*a) := ball_subset_ball (by linarith : (1:ℝ) ≤ 2-2*a) hp
  have hv := grad.chart ha hp'
  rw [← mul_div_assoc] at hv
  have hs : t/a ≤ 1/2 := (div_le_iff₀ ha).mpr (by linarith)
  have hsup (z : X) (hz : z ∈ closedBall 0 1) :
      error (zoom p a u) (green (zoom p a u)) (t/a) z ≤ (a^2)⁻¹*M := by
    rw [error_zoom u p z ha, mul_div_cancel₀ _ ha.ne']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply hM
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.le]
    exact (mul_le_of_le_one_right ha.le (mem_closedBall_zero_iff.mp hz)).trans (by linarith)
  have hu := (P.dilate ha ha1).unit laws hv root hfloor hθ hθ1 (by positivity) hs hsup
  rw [error_zoom u p 0 ha, mul_div_cancel₀ _ ha.ne', smul_zero, add_zero,
    inv_mul_le_iff₀ (by positivity : 0 < a^2)] at hu
  refine hu.trans ?_
  apply le_trans _ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (P.cost_dilate hθ ha ha1) (sq_nonneg t)))
  exact le_of_eq (by field_simp)

end PDEWeak.RoughContact
