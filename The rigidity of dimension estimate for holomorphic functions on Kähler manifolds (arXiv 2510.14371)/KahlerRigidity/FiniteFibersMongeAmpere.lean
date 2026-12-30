import KahlerRigidity.FiniteFibersDeterminant

/-!
# The logarithmic Monge–Ampère integral counts actual sheets

No additional functions separating different points of a fiber are
needed for the area identity. The integral is over the source, in any
countable regular atlas. The upper bounds in the two finiteness
criteria are hypotheses, not consequences of polynomial growth here.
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

open Complex
open scoped ComplexConjugate

theorem pairing_cauchy (v w : E) :
    ‖pairing v w‖^2 ≤ squareNorm v * squareNorm w := by
  have he : ‖pairing v w‖ ≤ ∑ j, ‖v j‖ * ‖w j‖ := by
    simpa only [pairing,norm_mul,norm_conj] using norm_sum_le Finset.univ (fun j => conj (v j)*w j)
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖v j‖) (fun j => ‖w j‖))

theorem logPotential_psh {G : E → E} {x : E} (hg : AnalyticAt ℂ G x)
    (z h : E) {r : ℝ} (hr : 0 < r) :
    r^2 * squareNorm (fderiv ℂ G x h) / (charge G z r x)^2 ≤
      (antiWirtinger (fun y => wirtinger (logPotential G z r) y h) x h).re := by
  let v := G x - z
  let w := fderiv ℂ G x h
  have hw : pairing w w = (squareNorm w : ℂ) := by
    simp only [pairing,squareNorm,ofReal_sum,ofReal_pow,Complex.conj_mul']
  have he : pairing w v = conj (pairing v w) := by
    simp only [pairing,map_sum,map_mul,starRingEnd_self_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [logPotential_second hg _ _ _ hr,hw,he,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← ofReal_mul,← ofReal_sub,← ofReal_pow,← ofReal_div,ofReal_re]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  change r^2 * squareNorm w ≤ squareNorm w * (r^2 + squareNorm v) - ‖pairing v w‖^2
  linarith [pairing_cauchy v w]

namespace RegularAtlas

variable (A : RegularAtlas F)

/-- Integral of the real part of the Levi determinant in the source
charts. The integrand is nonnegative before conversion to ENNReal. -/
def logMass (z : E) (r : ℝ) : ℝ≥0∞ :=
  ∑' i, ∫⁻ x in A.domain i,
    ENNReal.ofReal (leviMatrix (logPotential (A.localMap i) z r) x).det.re

theorem logMass_eq (hf : MDifferentiable Iₙ Iₙ F) (z : E) {r : ℝ} (hr : 0 < r) :
    A.logMass z r = A.mass (kernel z r) := by
  apply tsum_congr
  intro i
  apply setLIntegral_congr_fun (A.domain_measurable i)
  rintro _ ⟨x,hx,rfl⟩
  exact levi_density_log (analytic_in_chart hf (A.center i) _
    ((A.chart i).map_source (A.cell_source i hx))) z hr

theorem logMass_formula (hf : MDifferentiable Iₙ Iₙ F) (z : E) {r : ℝ} (hr : 0 < r) :
    A.logMass z r = ∫⁻ y, multiplicity F y * kernel z r y := by
  rw [A.logMass_eq hf z hr,A.mass_eq hf (kernel_measurable z hr)]

theorem finite_of_logMass [SecondCountableTopology X] (hf : MDifferentiable Iₙ Iₙ F)
    {z : E} {r : ℝ} (hr : 0 < r) (hm : A.logMass z r < ∞) :
    ∀ᵐ y : E ∂volume, (F ⁻¹' {y}).Finite := by
  rw [A.logMass_eq hf z hr] at hm
  refine A.finite_fibers_ae hf (kernel_measurable z hr) ?_ hm.ne
  intro y
  have := squareNorm_nonneg (y-z)
  unfold kernel
  positivity

/-- Uniform centered mass control implies a uniform bound on all
regular fibers. All points in the fiber are counted. -/
theorem actual_fiber_bound (hf : MDifferentiable Iₙ Iₙ F)
    {z : E} {N : ℕ} (hz : F ⁻¹' {z} ⊆ regular F)
    (hm : ∀ R > (0 : ℝ), ∃ r > (0 : ℝ), r ≤ R ∧
      A.logMass z r ≤ (N : ℝ≥0∞) * projectiveMass n) :
    (F ⁻¹' {z}).Finite ∧ (F ⁻¹' {z}).ncard ≤ N := by
  have h : ∀ R > (0 : ℝ), ∃ r > (0 : ℝ), r ≤ R ∧
      A.mass (kernel z r) ≤ (N : ℝ≥0∞) * projectiveMass n := by
    intro R hR
    obtain ⟨r,hr,hsmall,hm'⟩ := hm R hR
    exact ⟨r,hr,hsmall,by rwa [← A.logMass_eq hf z hr]⟩
  simpa only [inter_eq_right.mpr hz] using A.fiber_bound_of_kernel hf h

end RegularAtlas

end KahlerRigidity.CheegerColding.HolomorphicImage
