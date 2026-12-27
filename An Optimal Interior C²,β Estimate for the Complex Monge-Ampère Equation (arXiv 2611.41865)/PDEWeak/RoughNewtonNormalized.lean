import PDEWeak.RoughNewtonEndpoint
import PDEWeak.RoughNewtonFundamental

/-!
# The two Newton Hessian estimates with the unit-mass fundamental solution

The real Laplacian of the kernel used for the annular estimates has a
fixed positive mass. Dividing by that mass gives the fundamental solution
and scales the weak Hessian bound by the same factor. The estimates hold
in any prescribed real orthonormal basis on the unit ball.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal Matrix.Norms.Elementwise
open PshLines.FirstPass (ComplexModel)
open InteriorCMA InteriorCMA.Annuli InteriorCMA.Poisson
noncomputable section
namespace PDEWeak.RoughNewton

variable {n : ℕ} {o : ComplexModel n} {u v w : ComplexModel n → ℝ}
  {A B M H : ℝ}
local notation "X" => ComplexModel n
local notation "I" => Fin (2*n)

/-- Normalization of the entire potential, including points outside
the support of the source. -/
theorem fundamental_conv (o : X) (v : X → ℝ) :
    conv fundamental (mask o v) =
      fun x => (∫ y : X, rho n y)⁻¹ * newtonPotential o v x := by
  funext x
  rw [← div_eq_inv_mul]
  simp only [conv, fundamental, newtonPotential, smul_eq_mul, ← mul_div_assoc, integral_div]

/-- The weak Hessian bound scales exactly by the reciprocal mass. -/
theorem BoundedHessian.of_newtonPotential (h : BoundedHessian o (newtonPotential o v) A)
    (hn : 2 ≤ n) :
    BoundedHessian o (conv fundamental (mask o v)) (A / (∫ y : X, rho n y)) := by
  let _ : NeZero n := ⟨by omega⟩
  have hm : 0 < (∫ y : X, rho n y) := mass_pos n
  rw [fundamental_conv, div_eq_inv_mul]
  simpa only [abs_of_pos (inv_pos.mpr hm)] using h.scale (∫ y : X, rho n y)⁻¹

/-- Uniform in the potential, time, centre and orthonormal basis. Each
time needs only the source and weak Harnack bounds at that time. -/
theorem fundamental_normalized_matrix_bound (hn : 2 ≤ n) (hM : 0 ≤ M) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (o : X) (u : X → ℝ), Continuous u →
      ∀ t : ℝ, 0 < t → t ≤ 1/8 →
      (∀ z ∈ ball o (3/2), 0 ≤ normalized u t z ∧ normalized u t z ≤ M) →
      (∀ x ∈ ball o 1, WeakHarnack (normalized u t) x H) →
      ∀ b : OrthonormalBasis I ℝ X, ∃ V : X → Matrix I I ℝ,
      (∀ i j, RoughPoisson.Entry o 1 (conv fundamental (mask o (normalized u t)))
        (b i) (b j) (fun x => V x i j)) ∧
      MemLp V ⊤ (volume.restrict (ball o 1)) ∧
      ∀ᵐ x ∂volume.restrict (ball o 1), (V x).IsSymm ∧ ‖V x‖ ≤ C := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨A,hA,h⟩ := potential_hessian_bound hn hM hH
  have hc := div_nonneg hA (mass_pos (E := X) n).le
  refine ⟨_, hc, ?_⟩
  intro o u hu t ht _ hv hh b
  have huv : Continuous (normalized u t) :=
    ((continuous_green hu ht.le).sub hu).div_const _
  exact ((h o _ huv hv hh).of_newtonPotential hn).matrix hc b

/-- The same kernel normalization on both sides leaves the Green
second-order coefficient unchanged in the pointwise limit. -/
theorem Represents.fundamental_limit (h : Represents o u w) (hn : 2 ≤ n)
    (hu : Continuous u) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hi : Integrable (mask o w) volume) (hb : ∀ᵐ y, |mask o w y| ≤ B)
    (hv : ∀ t, 0 < t → t ≤ 1/8 → ∀ z ∈ ball o (3/2),
      0 ≤ normalized u t z ∧ normalized u t z ≤ M) (x : X) :
    Tendsto (fun t => conv fundamental (mask o (normalized u t)) x) (𝓝[>] (0:ℝ))
      (𝓝 (conv fundamental (mask o w) x / (8*((n:ℝ)+1)))) := by
  simp only [fundamental_conv, mul_div_assoc]
  exact (h.potential_limit_all hn hu hB hM hi hb hv x).const_mul _

/-- The limiting matrix estimate holds for every representative of
the Laplacian satisfying the same masked density bounds. -/
theorem fundamental_laplacian_matrix_bound (hn : 2 ≤ n)
    (hM : 0 ≤ M) (hH : 0 ≤ H) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (o : X) (u w : X → ℝ), Continuous u → Represents o u w →
      Integrable (mask o w) volume → (∀ᵐ y, |mask o w y| ≤ B) →
      (∀ t, 0 < t → t ≤ 1/8 → ∀ z ∈ ball o (3/2),
        0 ≤ normalized u t z ∧ normalized u t z ≤ M) →
      (∀ t, 0 < t → t ≤ 1/8 → ∀ x ∈ ball o 1, WeakHarnack (normalized u t) x H) →
      ∀ b : OrthonormalBasis I ℝ X, ∃ V : X → Matrix I I ℝ,
      (∀ i j, RoughPoisson.Entry o 1 (conv fundamental (mask o w))
        (b i) (b j) (fun x => V x i j)) ∧
      MemLp V ⊤ (volume.restrict (ball o 1)) ∧
      ∀ᵐ x ∂volume.restrict (ball o 1), (V x).IsSymm ∧ ‖V x‖ ≤ C := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨A,hA,h⟩ := laplacian_potential_bound hn hM hH hB
  have hc := div_nonneg hA (mass_pos (E := X) n).le
  refine ⟨_, hc, ?_⟩
  intro o u w hu hΔ hi hb hv hh b
  exact ((h o u w hu hΔ hi hb hv hh).of_newtonPotential hn).matrix hc b

end PDEWeak.RoughNewton
