import KahlerRigidity.Growth
import KahlerRigidity.RealLaplacian
import KahlerRigidity.Jets
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.MeasureTheory.Measure.Real

/-!
# The second dimension threshold

The geometric compactness and harmonicity theorems used in §4 are external.
Their required consequences are specified by `LiuLimit`, including the
common approximations used to pass to squares. The coefficient ring and
the polynomial Laplacian are the same as in `Harmonic`.
-/

noncomputable section

namespace KahlerRigidity

open MvPolynomial Filter MeasureTheory

variable {X : Type*} [PseudoMetricSpace X]

/-- Local uniform convergence along the same sequence of comparison maps. -/
def Approximates {σ : Type*} (s : Finset σ) (u : ℕ → (σ → ℂ) → X)
    (f : ℕ → X → ℂ) (P : MvPolynomial σ ℂ) :=
  TendstoLocallyUniformlyOn (fun i x => f i (u i x)) (fun x => eval x P)
    atTop (mixedDomain s)

omit [PseudoMetricSpace X] in
theorem Approximates.square {σ : Type*} {s : Finset σ} {u : ℕ → (σ → ℂ) → X}
    {f : ℕ → X → ℂ} {P : MvPolynomial σ ℂ} (h : Approximates s u f P) :
    Approximates s u (fun i => (f i)^2) (P^2) := by
  have hc := P.continuous_eval.continuousOn (s := mixedDomain s)
  have h' := TendstoLocallyUniformlyOn.mul₀ h h hc hc
  simpa only [Approximates, pow_two, map_mul, Pi.mul_def] using h'

/-- Polynomial limit data from a collapsed sequence, cf. Lemma 4.1.
The number m+1 of scalar variables is k for k ≤ n, and n for k > n.
In the latter case precisely 2n-k of them are real. The dimension argument
only uses that some variable is real and that m+1 ≤ n.

The last field specifies harmonicity for polynomial limits of the sampled
functions in degrees d and 2d. It does not assume harmonicity of squares. -/
structure LiuLimit (A : Subalgebra ℂ (X → ℂ)) (p : X) (n d : ℕ) where
  m : ℕ
  fewer : m < n
  realVars : Finset (Option (Fin m))
  distinguished : none ∈ realVars
  sample : ℕ → (Option (Fin m) → ℂ) → X
  V : Submodule ℂ (MvPolynomial (Option (Fin m)) ℂ)
  dim_eq : Module.finrank ℂ V = Module.finrank ℂ (growthSpace A p d)
  bounded : ∀ P ∈ V, P.totalDegree ≤ d
  approximated : ∀ P ∈ V, ∃ f : ℕ → X → ℂ, (∀ i, f i ∈ growthSpace A p d) ∧
    Approximates realVars sample f P
  harmonicLimit : ∀ j : ℕ, j = d ∨ j = 2*d → ∀ (f : ℕ → X → ℂ),
    (∀ i, f i ∈ growthSpace A p j) → ∀ P,
    Approximates realVars sample f P →
    ∀ z ∈ mixedDomain realVars, euclideanLap realVars (fun w => eval w P) z = 0

variable {A : Subalgebra ℂ (X → ℂ)} {p : X} {n d : ℕ}

/-- Convert classical harmonicity to the polynomial identity used below. -/
theorem LiuLimit.harmonic (L : LiuLimit A p n d) (j : ℕ) (hj : j = d ∨ j = 2*d)
    (f : ℕ → X → ℂ) (hf : ∀ i, f i ∈ growthSpace A p j) (P)
    (ha : Approximates L.realVars L.sample f P) : lap L.realVars P = 0 :=
  (lap_eq_zero_iff L.realVars P).mpr (L.harmonicLimit j hj f hf P ha)

/-- Lemma 4.3, with the degree of a squared function changed to 2d. -/
theorem LiuLimit.harmonic_square (L : LiuLimit A p n d) :
    ∀ P ∈ L.V, lap L.realVars (P^2) = 0 := by
  intro P hP
  obtain ⟨f, hf, hlim⟩ := L.approximated P hP
  exact L.harmonic (2*d) (.inr rfl) _ (fun i => square_mem_growthSpace (hf i)) (P^2)
    hlim.square

/-- A collapsed polynomial limit forces the sharp dimension bound. -/
theorem LiuLimit.dimension_bound (L : LiuLimit A p n d) :
    Module.finrank ℂ (growthSpace A p d) ≤ N₃ n d := by
  have hh : ∀ P ∈ L.V, lap L.realVars P = 0 := by
    intro P hP
    obtain ⟨f, hf, hlim⟩ := L.approximated P hP
    exact L.harmonic d (.inl rfl) f hf P hlim
  rw [← L.dim_eq]
  refine (harmonic_space_bound L.distinguished L.V L.bounded hh L.harmonic_square).trans ?_
  unfold N₃
  rw [Fintype.card_fin]
  exact Nat.choose_le_choose d (by have := L.fewer; omega)

variable [MeasurableSpace X]

/-- The ball-volume condition preceding Theorem 1.5, for a given volume measure. -/
def MaximalVolumeGrowth (μ : Measure X) (n : ℕ) :=
  ∃ x : X, ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r →
    c * r^(2*n) ≤ (μ (Metric.ball x r)).toReal

/-- Theorem 1.8 conditional on the geometric collapsed-limit input. -/
theorem volume_growth_of_limit_alternative {μ : Measure X}
    (collapse : ¬MaximalVolumeGrowth μ n → Nonempty (LiuLimit A p n d))
    (hdim : N₃ n d + 1 ≤ Module.finrank ℂ (growthSpace A p d)) :
    MaximalVolumeGrowth μ n := by
  by_contra h
  obtain ⟨L⟩ := collapse h
  exact (Nat.not_succ_le_self _) (hdim.trans L.dimension_bound)

end KahlerRigidity
