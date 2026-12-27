import PDEWeak.RoughNewtonWeak
import PDEWeak.RoughNewtonDistribution

/-!
# The distributional Hessian of the Newton potential

An operator norm bound for the smooth kernels gives an L∞ representative
of every directional second derivative. This gives the L∞ bound in
the distributional sense before passing to the limit in t.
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

/-- Uniform in the two unit directions. Each representative acts on all
compact smooth tests in the unit ball. -/
def BoundedHessian (o : X) (F : X → ℝ) (A : ℝ) : Prop :=
  ∀ a b : X, ‖a‖ = 1 → ‖b‖ = 1 →
    ∃ G : X → ℝ, RoughPoisson.Entry o 1 F a b G ∧
      MemLp G ∞ (volume.restrict (ball o 1)) ∧
        ∀ᵐ x ∂volume.restrict (ball o 1), |G x| ≤ A

theorem bounded_potential (hn : 2 ≤ n) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hi : Integrable (mask o w) volume) (hb : ∀ᵐ y, |mask o w y| ≤ B)
    (hc : ∀ s, 0 < s → s ≤ 1/8 → ∀ x ∈ ball o 1,
      ‖fderiv ℝ (fderiv ℝ (conv (cap (regular s)) (mask o w))) x‖ ≤ A) :
    BoundedHessian o (newtonPotential o w) A := by
  obtain ⟨D,hD,hs⟩ := regular_values (n := n)
  obtain ⟨M,hM,hm⟩ := uniform_conv_bound hn hB hD
  let v (j : ℕ) := conv (cap (regular (scale j))) (mask o w)
  have hd (j : ℕ) : ContDiff ℝ ∞ (v j) :=
    smooth_conv (cap_compact _) (cap_smooth (regular_smooth hn (scale_bounds j).1))
      hi.locallyIntegrable
  have hv (j : ℕ) (x : X) (hx : x ∈ ball o 1) : |v j x| ≤ M := by
    have hx' : x ∈ ball o (5/4) := ball_subset_ball (by norm_num) hx
    unfold v
    rw [cap_conv hx']
    exact hm o _ _ (scale j) (scale_bounds j).1 hb (mask_support _ _)
      (fun _ hy => regular_eq hn (scale_bounds j).1 hy) (hs _ (scale_bounds j).1) x hx'
  have hh (j : ℕ) : ∀ x ∈ ball o 1, ‖fderiv ℝ (fderiv ℝ (v j)) x‖ ≤ A :=
    hc _ (scale_bounds j).1 (scale_bounds j).2
  have ht (x : X) (hx : x ∈ ball o 1) :
      Tendsto (fun j => v j x) atTop (𝓝 (newtonPotential o w x)) := by
    apply (regular_limit hn hB hi hb x).congr
    exact fun _ => (cap_conv (ball_subset_ball (by norm_num) hx) _ w).symm
  exact weak_hessian_limit hA hM hd hv hh ht

/-- The potential Hessian estimate before passing to the limit in t. -/
theorem potential_hessian_bound (hn : 2 ≤ n) (hM : 0 ≤ M) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (o : X) (v : X → ℝ), Continuous v →
      (∀ z ∈ ball o (3/2), 0 ≤ v z ∧ v z ≤ M) →
      (∀ x ∈ ball o 1, WeakHarnack v x H) →
      BoundedHessian o (newtonPotential o v) C := by
  obtain ⟨C,hC,h⟩ := hessian_bound hn hM hH
  refine ⟨C,hC,?_⟩
  intro o v hv hb hh
  have hi : Integrable (mask o v) volume :=
    (mask_cont o hv).integrable_of_hasCompactSupport (cutoff o).hasCompactSupport.mul_right
  exact bounded_potential hn hM hC hi (Eventually.of_forall (source_bound hM hb))
    (h o v hv hb hh)

end PDEWeak.RoughNewton
