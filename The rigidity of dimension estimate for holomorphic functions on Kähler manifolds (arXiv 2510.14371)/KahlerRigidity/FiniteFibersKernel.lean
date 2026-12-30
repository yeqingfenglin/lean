import KahlerRigidity.FiniteFibersScaling
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Jacobian integrals with Fubini–Study weights

Translate and dilate the volume density of the affine chart of projective
space. Its total mass is positive, finite, and independent of both
parameters. A bound by N times that mass at arbitrarily small scales
bounds the number of regular preimages by N.
-/

noncomputable section
set_option autoImplicit false

open PoincareMT Filter Set MeasureTheory TopologicalSpace
open scoped Manifold Bundle Topology ENNReal

namespace KahlerRigidity.CheegerColding.HolomorphicImage

variable {n k : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ,E)
variable {F : X → Fin n → ℂ}

def squareNorm (x : E) : ℝ := ∑ i, ‖x i‖^2

def kernel (z : E) (r : ℝ) (y : E) : ℝ≥0∞ :=
  ENNReal.ofReal (r^2 / (r^2 + squareNorm (y-z))^(n+1))

def unitKernel (x : E) : ℝ≥0∞ := ENNReal.ofReal ((1 + squareNorm x)^(n+1))⁻¹

def projectiveMass (n : ℕ) : ℝ≥0∞ := ∫⁻ x : Fin n → ℂ, unitKernel x

theorem squareNorm_nonneg (x : E) : 0 ≤ squareNorm x := by
  unfold squareNorm
  positivity

theorem norm_sq_le (x : E) : ‖x‖^2 ≤ squareNorm x := by
  apply (Real.le_sqrt (norm_nonneg _) (squareNorm_nonneg x)).mp
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  apply (Real.le_sqrt (norm_nonneg _) (squareNorm_nonneg x)).mpr
  exact Finset.single_le_sum (f := fun i => ‖x i‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem unitKernel_pos (x : E) : 0 < unitKernel x := by
  unfold unitKernel
  have := squareNorm_nonneg x
  positivity

theorem unitKernel_measurable : Measurable (unitKernel (n := n)) := by
  unfold unitKernel squareNorm
  fun_prop

theorem projectiveMass_pos : 0 < projectiveMass n := by
  rw [projectiveMass,lintegral_pos_iff_support unitKernel_measurable]
  have he : Function.support (unitKernel (n := n)) = univ :=
    eq_univ_of_forall fun x => (unitKernel_pos x).ne'
  rw [he]
  exact volume.measure_pos_of_mem_nhds (univ_mem : univ ∈ 𝓝 (0 : E))

private theorem real_dimension : Module.finrank ℝ E = 2*n := by
  simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]

theorem projectiveMass_lt_top : projectiveMass n < ∞ := by
  have hdim : (Module.finrank ℝ E : ℝ) < 2 * (n+1 : ℝ) := by
    rw [real_dimension]
    push_cast
    linarith
  have hi := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure E)) hdim
  replace hi := hi.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_enorm] at hi
  refine lt_of_le_of_lt (lintegral_mono ?_) hi
  intro x
  have hp : 0 ≤ 1 + ‖x‖^2 := by positivity
  dsimp only
  rw [show -(2 * (n+1 : ℝ)) / 2 = - ((↑(n+1) : ℝ)) by push_cast; ring,
    Real.rpow_neg hp,Real.rpow_natCast,Real.enorm_of_nonneg (by positivity)]
  exact ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity)
    (pow_le_pow_left₀ hp (add_le_add_right (norm_sq_le x) 1) (n+1)))

theorem kernel_eq (z : E) {r : ℝ} (hr : 0 < r) (x : E) :
    kernel z r x = ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| *
      rescaleWeight unitKernel z r x := by
  have hsq : squareNorm (r⁻¹ • (x-z)) = (r^2)⁻¹ * squareNorm (x-z) := by
    simp only [squareNorm,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_of_pos hr,mul_pow,inv_pow,Finset.mul_sum]
  unfold kernel rescaleWeight unitKernel
  rw [hsq,real_dimension,abs_of_pos (by positivity : 0 < (r^(2*n))⁻¹),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h : 1 + (r ^ 2)⁻¹ * squareNorm (x - z) =
      (r^2 + squareNorm (x - z)) / r^2 := by
    field_simp
  rw [h,div_pow,pow_mul,pow_succ,pow_succ,inv_div]
  have := squareNorm_nonneg (x-z)
  field_simp
  rw [pow_succ (r^2) n,mul_comm]

theorem kernel_measurable (z : E) {r : ℝ} (hr : 0 < r) :
    Measurable (kernel z r) := by
  simp_rw [funext (kernel_eq z hr)]
  exact measurable_const.mul (rescaleWeight_measurable unitKernel_measurable z r)

open private scaled_integral from KahlerRigidity.FiniteFibersScaling

theorem kernel_total (z : E) {r : ℝ} (hr : 0 < r) :
    (∫⁻ y, kernel z r y) = projectiveMass n := by
  rw [funext (kernel_eq z hr),
    lintegral_const_mul _ (rescaleWeight_measurable unitKernel_measurable z r),
    ← scaled_integral (rescaleWeight_measurable unitKernel_measurable z r) hr z]
  simp [projectiveMass,rescaleWeight,inv_smul_smul₀ hr.ne']

namespace RegularAtlas

variable (A : RegularAtlas F)

theorem kernel_mass (hf : MDifferentiable Iₙ Iₙ F) (z : E) {r : ℝ} (hr : 0 < r) :
    A.mass (kernel z r) = ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| *
      A.mass (rescaleWeight unitKernel z r) := by
  have hm := rescaleWeight_measurable unitKernel_measurable z r
  rw [A.mass_eq hf (kernel_measurable z hr),A.mass_eq hf hm]
  rw [← lintegral_const_mul _ (f := fun x => multiplicity F x * rescaleWeight unitKernel z r x)
    ((A.multiplicity_measurable hf).mul hm)]
  exact lintegral_congr fun y => by rw [kernel_eq _ hr,mul_left_comm]

theorem fiber_bound_of_kernel (hf : MDifferentiable Iₙ Iₙ F)
    {z : E} {N : ℕ}
    (h : ∀ R > (0 : ℝ), ∃ r > (0 : ℝ), r ≤ R ∧
      A.mass (kernel z r) ≤ (N : ℝ≥0∞) * projectiveMass n) :
    (regular F ∩ F ⁻¹' {z}).Finite ∧ (regular F ∩ F ⁻¹' {z}).ncard ≤ N := by
  apply A.regular_fiber_bound_of_weight hf unitKernel_measurable projectiveMass_pos.ne'
    projectiveMass_lt_top.ne
  intro R hR
  obtain ⟨r,hr,hsmall,hm⟩ := h R hR
  refine ⟨r,hr,hsmall,?_⟩
  rw [A.kernel_mass hf z hr,← kernel_total z hr,funext (kernel_eq z hr),
    lintegral_const_mul _ (rescaleWeight_measurable unitKernel_measurable z r),
    mul_left_comm (N : ℝ≥0∞)] at hm
  exact (ENNReal.mul_le_mul_iff_right (by positivity) ENNReal.ofReal_ne_top).mp hm

end RegularAtlas

end KahlerRigidity.CheegerColding.HolomorphicImage
