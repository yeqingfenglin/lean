import KahlerRigidity.Comparison
import KahlerRigidity.Ascoli

/-!
# The second threshold via comparison maps and scalar limit analysis

The passage to a converging sequence of functions is proved here, including
convergence at moving points. The identification of the scalar limits as
polynomials and the harmonicity theorem on the limit remain explicit inputs.
-/

noncomputable section
namespace KahlerRigidity

open MvPolynomial MeasureTheory Filter

variable {X : Type*} [MetricSpace X] {A : Subalgebra ℂ (X → ℂ)}
  {p : X} {n d : ℕ}

namespace Comparison

/-- The two analytic inputs on a given limit model. No existence of
subsequences, independence of limit functions or degree bound is assumed. -/
structure LimitAnalysis (L : Comparison p n) (A : Subalgebra ℂ (X → ℂ)) (d : ℕ) : Prop where
  polynomial : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ f : ℕ → X → ℂ,
    (∀ i, f i ∈ growthSpace A p d) → (∀ i y, dist p y ≤ L.radius (φ i) → ‖f i y‖ ≤ 1) →
    ∀ F, TendstoLocallyUniformlyOn (fun i z => f i (L.sample (φ i) z)) F atTop
      (mixedDomain L.realVars) →
    ∃ P : MvPolynomial (Option (Fin L.m)) ℂ, (mixedDomain L.realVars).EqOn F (fun z => eval z P)
  harmonic : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ j : ℕ, j = d ∨ j = 2*d →
    ∀ (f : ℕ → X → ℂ), (∀ i, f i ∈ growthSpace A p j) → ∀ P,
    Approximates L.realVars (L.sample ∘ φ) f P →
    ∀ z ∈ mixedDomain L.realVars, euclideanLap L.realVars (fun w => eval w P) z = 0

variable (L : Comparison p n)

/-- The sequence of normalized pullbacks has a locally uniformly convergent
subsequence. This step uses no limit equation. -/
theorem compactness (hc : InteriorGradient p A) (h : ThreeCircle p A)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {f : ℕ → X → ℂ}
    (hg : ∀ i, f i ∈ growthSpace A p d)
    (hn : ∀ i y, dist p y ≤ L.radius (φ i) → ‖f i y‖ ≤ 1) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ F,
      TendstoLocallyUniformlyOn (fun i z => f (ψ i) (L.sample (φ (ψ i)) z)) F atTop
        (mixedDomain L.realVars) := by
  let g := fun i z => f i (L.sample (φ i) z)
  have hb (z : Option (Fin L.m) → ℂ) (hz : z ∈ mixedDomain L.realVars) :
      ∃ M : ℝ, ∀ᶠ i in atTop, ‖g i z‖ ≤ M := by
    refine ⟨(2+‖z‖)^d,?_⟩
    filter_upwards [hφ.tendsto_atTop.eventually (L.bounds z hz)] with i hi
    have hR : 1 ≤ 2 + ‖z‖ := by linarith [norm_nonneg z]
    simpa only [one_mul] using h.rescale (hg i) (L.pos (φ i)) zero_lt_one (hn i) hR hi
  exact compactness_of_asymptotic_control ⟨0,zero_mem_mixed _⟩ g hb
    (L.pullback_control hc h hφ hg hn)

/-- Obtain the scalar compactness used in the finite-family argument. -/
def scalar (hc : InteriorGradient p A) (h : ThreeCircle p A) (ha : L.LimitAnalysis A d) :
    ScalarCompactness A p n d where
  m := L.m
  fewer := L.fewer
  realVars := L.realVars
  distinguished := L.distinguished
  radius := L.radius
  pos := L.pos
  sample := L.sample
  bounds := L.bounds
  functions := by
    intro φ hφ f hg hn
    obtain ⟨ψ,hψ,F,hF⟩ := L.compactness hc h hφ hg hn
    obtain ⟨P,hP⟩ := ha.polynomial (φ ∘ ψ) (hφ.comp hψ) (f ∘ ψ)
      (fun i => hg (ψ i)) (fun i => hn (ψ i)) F hF
    exact ⟨ψ,hψ,P,hF.congr_right hP⟩
  points := fun _ hφ _ hy => L.moving_points hc h d hφ hy
  harmonic := ha.harmonic

end Comparison

variable [ProperSpace X] [MeasurableSpace X] {μ : Measure X}

/-- Theorem 1.8 under three-circle and interior estimates, the geometric
collapse alternative and the scalar limit equations. -/
theorem volume_growth_of_comparison (h : ThreeCircle p A) (hg : InteriorGradient p A)
    (hc : ∀ f ∈ A, Continuous f)
    (collapse : ¬MaximalVolumeGrowth μ n → ∃ L : Comparison p n, L.LimitAnalysis A d)
    (hdim : N₃ n d + 1 ≤ Module.finrank ℂ (growthSpace A p d)) :
    MaximalVolumeGrowth μ n := by
  apply volume_growth_of_limit_alternative _ hdim
  intro hneg
  obtain ⟨L,hL⟩ := collapse hneg
  exact (L.scalar hg h hL).toLiuLimit h hc

/-- Theorem 1.9 after the uniformization implication. -/
theorem second_rigidity_of_comparison [ChartedSpace (Fin n → ℂ) X]
    (h : ThreeCircle p (holomorphicAlgebra n))
    (hg : InteriorGradient p (holomorphicAlgebra n))
    (collapse : ¬MaximalVolumeGrowth μ n →
      ∃ L : Comparison p n, L.LimitAnalysis (holomorphicAlgebra n) d)
    (uniformization : MaximalVolumeGrowth μ n → BiholomorphicToSpace n X)
    (hdim : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    MaximalVolumeGrowth μ n ∧ BiholomorphicToSpace n X := by
  have hm := volume_growth_of_comparison h hg
    (fun f hf => MDifferentiable.continuous hf) collapse hdim
  exact ⟨hm,uniformization hm⟩

end KahlerRigidity
