import Applications.ConeFrame
import Applications.ConePoleBasic
import KahlerRigidity.UniformWeightOperators

/-!
# Inputs for induction on the rank of an affine frame

The first input lifts individual approximate real coordinates. The
second promotes separation on a smaller shell to a single holomorphic
function separating its center from that of the original ball.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle ENNReal InnerProductSpace

namespace CheegerColding.ConePotential

open KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m k : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {q x : X} {R δ ε s a c : ℝ} {u : X → ℝ} {b : Fin k → X → ℝ}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))




def CoordinateApproximation (n : ℕ) [ChartedSpace (Fin n → ℂ) X] : Prop :=
  ∀ a : ℝ, 0 < a → ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧
    ∀ (q : X) (R : ℝ), 0 < R → ∀ {k : ℕ} (b : Fin k → X → ℝ) (u : X → ℝ),
      Sharp K q R δ u → Frame D q R δ b →
      ∀ i, ∃ f : X → ℂ, MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ,ℂ) f (ball q (R/2)) ∧
        f q = 0 ∧ (∀ y ∈ ball q (R/2), ‖f y‖ ≤ B) ∧
        ∀ y ∈ ball q (R/3), |(f y).re - (b i y - b i q)/R| ≤ a

def ShellPromotion (n : ℕ) [ChartedSpace (Fin n → ℂ) X] : Prop :=
  ∀ c : ℝ, 0 < c → ∀ (N : ℕ) (B : ℝ), 0 < B → ∃ B' : ℝ, 0 < B' ∧
    ∀ (q : X) (R : ℝ), 0 < R → ∀ (x : X) (s : ℝ) (u : X → ℝ),
      Sharp K q R (1/1000) u → R/10 ≤ dist q x → dist q x ≤ R/4 →
      c*R ≤ s → s ≤ R/12 → ShellFamily n x s N B →
      ∃ f : X → ℂ, MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ,ℂ) f (ball q (R/2)) ∧
        f q = 0 ∧ (∀ y ∈ ball q (R/2), ‖f y‖ ≤ B') ∧ 1 ≤ ‖f x‖

open UniformWeight

def BallSolve (n : ℕ) [ChartedSpace (Fin n → ℂ) X] : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q : X) (R : ℝ) (u : X → ℝ), 0 < R →
    Sharp K q R (1/1000) u → ∀ (c d φ : X → ℝ),
    ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ c → ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ d → ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ φ →
    (∀ x ∈ ball q R, ∀ v, 0 ≤ K.planeTrace φ x v) →
    ∃ f : X → ℂ, MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ,ℂ) f (ball q (3*R/5)) ∧
      IntegrableOn (fun x => ‖f x - ((c x : ℂ) + Complex.I * d x)‖^2 * Real.exp (-φ x))
        (ball q (3*R/5)) g.volumeMeasure ∧
      (∫ x in ball q (3*R/5), ‖f x - ((c x : ℂ) + Complex.I * d x)‖^2 *
        Real.exp (-φ x) ∂g.volumeMeasure) ≤ C * R^2 *
        ∫ x in ball q R, g.inner x (dbar K c d x) (dbar K c d x) * Real.exp (-φ x)
          ∂g.volumeMeasure

theorem Sharp.weaken (h : Sharp K q R δ u) (hle : δ ≤ ε) : Sharp K q R ε u where
  smooth := h.smooth
  laplacian := h.laplacian
  value := fun x hx => (h.value x hx).trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
  levi := by
    intro y hy v
    have hn : 0 ≤ g.inner y v v := by
      by_cases hv : v = 0
      · simp [hv]
      exact (g.pos y v hv).le
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hle _) hn).trans (h.levi y hy v)
  gradient := fun x hx => (h.gradient x hx).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) _)
  hessianMean := h.hessianMean.weaken hle
  gradientMean := h.gradientMean.weaken (mul_le_mul_of_nonneg_right hle (sq_nonneg _))

end CheegerColding.ConePotential
