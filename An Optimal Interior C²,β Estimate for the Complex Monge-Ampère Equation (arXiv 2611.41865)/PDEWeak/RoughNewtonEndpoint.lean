import PDEWeak.RoughNewtonClosure
import PDEWeak.RoughNewtonPotential

/-!
# The Newton potential proof of the endpoint estimate

First remove the regularization of the Newton kernel at each fixed t.
Then let t tend to zero for the actual Newton potentials. The uniform
distributional Hessian bound survives both limits.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
open MeasureTheory Metric Set Filter Laplacian
open scoped ContDiff Topology ENNReal
open PshLines.FirstPass (ComplexModel)
open InteriorCMA InteriorCMA.Annuli InteriorCMA.Poisson
noncomputable section
namespace PDEWeak.RoughNewton
variable {n : ℕ} {o x y : ComplexModel n} {u v w p q : ComplexModel n → ℝ}
  {M H A B U r s : ℝ}
local notation "X" => ComplexModel n

/-- The same estimate for the Newton potential of the actual Laplacian.
The order of limits allows for a merely bounded Laplacian density. -/
theorem laplacian_potential_bound (hn : 2 ≤ n) (hM : 0 ≤ M) (hH : 0 ≤ H) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (o : X) (u w : X → ℝ), Continuous u → Represents o u w →
      Integrable (mask o w) volume → (∀ᵐ y, |mask o w y| ≤ B) →
      (∀ t, 0 < t → t ≤ 1/8 → ∀ z ∈ ball o (3/2),
        0 ≤ normalized u t z ∧ normalized u t z ≤ M) →
      (∀ t, 0 < t → t ≤ 1/8 → ∀ x ∈ ball o 1, WeakHarnack (normalized u t) x H) →
      BoundedHessian o (newtonPotential o w) C := by
  obtain ⟨C,hC,h⟩ := potential_hessian_bound hn hM hH
  obtain ⟨A,hA,ha⟩ := conv_bound (n := n) hn hM
  let D := 8*((n:ℝ)+1)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨|D| * C,by positivity,?_⟩
  intro o u w hu hΔ hw hb hv hh
  let v (j : ℕ) := normalized u (scale j)
  let N (j : ℕ) := newtonPotential o (v j)
  let F (x : X) := newtonPotential o w x / D
  have hc (j : ℕ) : Continuous (v j) :=
    ((continuous_green hu (scale_bounds j).1.le).sub hu).div_const _
  have hmask (j : ℕ) : ∀ᵐ y, |mask o (v j) y| ≤ M :=
    Eventually.of_forall (source_bound hM (hv _ (scale_bounds j).1 (scale_bounds j).2))
  have hm (j : ℕ) : AEStronglyMeasurable (N j) (volume.restrict (ball o 1)) :=
    measurable_potential hn hM ((mask_cont o (hc j)).integrable_of_hasCompactSupport
      (cutoff o).hasCompactSupport.mul_right) (hmask j)
  have hbound (j : ℕ) (x : X) (hx : x ∈ ball o 1) : |N j x| ≤ A :=
    ha o _ (hmask j) (mask_support o (v j)) x (ball_subset_ball (by norm_num) hx)
  have hN (j : ℕ) : BoundedHessian o (N j) C :=
    h o _ (hc j) (hv _ (scale_bounds j).1 (scale_bounds j).2)
      (hh _ (scale_bounds j).1 (scale_bounds j).2)
  have ht (x : X) (hx : x ∈ ball o 1) : Tendsto (fun j => N j x) atTop (𝓝 (F x)) :=
    (hΔ.potential_limit hn hu hB hM hw hb hv x hx).comp scale_tendsto_right
  have h₁ : BoundedHessian o F C :=
    BoundedHessian.limit hC hA hm hbound hN ht
  have he : (fun x => D * F x) = newtonPotential o w := by
    funext x
    exact mul_div_cancel₀ _ hD.ne'
  rw [← he]
  exact h₁.scale D

end PDEWeak.RoughNewton
