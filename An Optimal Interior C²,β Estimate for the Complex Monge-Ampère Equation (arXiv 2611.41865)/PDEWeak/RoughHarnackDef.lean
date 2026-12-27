import KEBall.BedfordTaylorCoordinates
import InteriorCMA.Annuli
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Weak divergence inequalities for the normalized Green error

All integrals use ordinary real volume. The constant source is absorbed
by a positive radial quadratic at an arbitrary centre.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Filter Metric MeasureTheory Set InnerProductSpace KEBall
open scoped ContDiff ENNReal Gradient Topology RealInnerProductSpace
noncomputable section
namespace PDEWeak.RoughHarnack
variable {n : ℕ} {c K S R : ℝ}
local notation "X" => E n

open PshLines.FirstPass (ComplexModel)
open InteriorCMA.Annuli

structure Elliptic (Ω : Set X) (A : X → X →L[ℝ] X) (c K : ℝ) : Prop where
  measurable : AEStronglyMeasurable A (volume.restrict Ω)
  bounded : ∀ᵐ x ∂volume.restrict Ω, ‖A x‖ ≤ K
  coercive : ∀ᵐ x ∂volume.restrict Ω, ∀ v : X, c * ‖v‖^2 ≤ ⟪A x v,v⟫

structure Corrected (Ω : Set X) (v : X → ℝ) (A : X → X →L[ℝ] X) (c K S : ℝ) : Prop where
  elliptic : Elliptic Ω A c K
  regular : ContDiffOn ℝ 1 v Ω
  sub : ∀ (p : X) (ψ : X → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ Ω → (∀ x, 0 ≤ ψ x) →
    (∫ x in Ω, ⟪A x (∇ (fun z => v z + S * ‖z-p‖^2) x),∇ ψ x⟫) ≤ 0

def Estimate (n : ℕ) (c K S : ℝ) : Prop :=
  ∃ H : ℝ, 0 ≤ H ∧ ∀ (o : ComplexModel n) (v : ComplexModel n → ℝ)
    (A : E n → E n →L[ℝ] E n),
    Corrected (ball ((complexCoordinates n).symm o) (3/2))
      (v ∘ complexCoordinates n) A c K S →
    ∀ x ∈ ball o 1, WeakHarnack v x H

end PDEWeak.RoughHarnack
