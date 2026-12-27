import PDEWeak.RoughNewtonTransfer
import PDEWeak.RoughNewtonMatrix

/-!
# Passing from regularized kernels to the actual Newton potentials

The potentials of the normalized Green differences are uniformly
bounded and measurable on the unit ball. After the kernel limit,
the dyadic sequence of Green differences recovers the potential of
the Laplacian with exactly the factor 1 / (8 (n+1)).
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

theorem scale_tendsto_right : Tendsto scale atTop (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun j => (scale_bounds j).1⟩
  unfold scale
  simpa only [zero_div] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
    (by norm_num) (by norm_num)).div_const (8:ℝ)

theorem measurable_potential (hn : 2 ≤ n) (hB : 0 ≤ B)
    (hi : Integrable (mask o w) volume) (hb : ∀ᵐ y, |mask o w y| ≤ B) :
    AEStronglyMeasurable (newtonPotential o w) (volume.restrict (ball o 1)) := by
  let v (j : ℕ) := conv (cap (regular (scale j))) (mask o w)
  have hd (j : ℕ) : ContDiff ℝ ∞ (v j) :=
    smooth_conv (cap_compact _) (cap_smooth (regular_smooth hn (scale_bounds j).1))
      hi.locallyIntegrable
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun j => (hd j).continuous.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  apply (regular_limit hn hB hi hb x).congr
  exact fun _ => (cap_conv (ball_subset_ball (by norm_num) hx) _ w).symm

open scoped Matrix.Norms.Elementwise

/-- The estimate with a single symmetric real matrix, in an arbitrary
orthonormal basis. Its norm is the maximum of the absolute entries. -/
theorem potential_matrix_bound (hn : 2 ≤ n) (hM : 0 ≤ M) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (o : X) (v : X → ℝ), Continuous v →
      (∀ z ∈ ball o (3/2), 0 ≤ v z ∧ v z ≤ M) →
      (∀ x ∈ ball o 1, WeakHarnack v x H) →
      ∀ b : OrthonormalBasis (Fin (2*n)) ℝ X,
      ∃ V : X → Matrix (Fin (2*n)) (Fin (2*n)) ℝ,
      (∀ i j, RoughPoisson.Entry o 1 (newtonPotential o v) (b i) (b j)
        (fun x => V x i j)) ∧ MemLp V ⊤ (volume.restrict (ball o 1)) ∧
      ∀ᵐ x ∂volume.restrict (ball o 1), (V x).IsSymm ∧ ‖V x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := potential_hessian_bound hn hM hH
  exact ⟨C,hC,fun o v hv hb hh b => (h o v hv hb hh).matrix hC b⟩

end PDEWeak.RoughNewton
