import KahlerRigidity.CheegerColding.Holomorphic
import KahlerRigidity.CheegerColding.TestPairing
import KahlerRigidity.CheegerColding.WeakTest

/-!
# From compactly supported Laplace tests to scalar stability

The source tests can be supplied before choosing any functions of
polynomial growth. Normalized L¹ convergence suffices. In particular,
this formulation does not assume convergence of the function gradients,
source ball mean identities, or smoothness of the limiting functions.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open Filter MeasureTheory Metric Laplacian InnerProductSpace
open scoped ContDiff

variable {k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin k)

private lemma continuous_laplace_test {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    Continuous (Δ ψ) := by
  have hc : Continuous (iteratedFDeriv ℝ 2 ψ) :=
    hψ.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤))
  let e := EuclideanSpace.basisFun (Fin k) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis ψ e]
  exact continuous_finsetSum _ fun i _ =>
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ ![e i, e i]).continuous.comp hc

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  {D : BlowDown X (0 : EuclideanSpace ℝ (Fin k))} {A : Subalgebra ℂ (X → ℂ)}
  {p : X} {d : ℕ}

namespace BlowDown.Measured

/-- The approximation of Euclidean Laplacians by functions that annihilate
the source algebra. Reflection cancels the offset convention in Measured. -/
def LaplaceTests (M : D.Measured μ) (A : Subalgebra ℂ (X → ℂ)) : Prop :=
  ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    M.TestApprox A 0 (fun t => (Δ ψ) (-t))

variable [OpensMeasurableSpace X] [ProperSpace X]

theorem distributional (M : D.Measured μ)
    (hf : ∀ y r, 0 < r → μ (ball y r) ≠ ⊤)
    (hc : UniformGradient A) (h : ∀ x, ThreeCircle x A) (hcont : ∀ g ∈ A, Continuous g)
    (ht : M.LaplaceTests A)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {f : ℕ → X → ℂ} (hg : ∀ i, f i ∈ growthSpace A p d)
    (hn : ∀ i y, dist (D.center (φ i)) y ≤ D.scale (φ i) → ‖f i y‖ ≤ 1)
    {F : E → ℂ} (hF : Continuous F)
    (ha : TendstoLocallyUniformly (fun i z => f i (D.sample (φ i) z)) F atTop) :
    DistributionalHarmonic F := by
  refine ⟨hF,fun ψ hψ hs => ?_⟩
  have hv := M.integral_test hf hc h hcont hφ hg hn ha hF
    ((continuous_laplace_test hψ).comp continuous_neg) (ht ψ hψ hs)
  rw [← integral_neg_eq_self]
  simpa only [Function.comp_apply, zero_sub] using hv

theorem stable_of_tests (M : D.Measured μ)
    (hf : ∀ y r, 0 < r → μ (ball y r) ≠ ⊤)
    (hc : UniformGradient A) (h : ∀ x, ThreeCircle x A) (hcont : ∀ g ∈ A, Continuous g)
    (ht : M.LaplaceTests A) (p : X) (d : ℕ) :
    D.MeanStable A p d := by
  intro φ hφ f hg hn F hF ha
  exact (M.distributional hf hc h hcont ht hφ hg hn hF ha).ballMean

end BlowDown.Measured
end KahlerRigidity.CheegerColding
