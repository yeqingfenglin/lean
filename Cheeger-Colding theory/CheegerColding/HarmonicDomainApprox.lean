import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Smooth compactly supported approximation of boundary data -/

noncomputable section
set_option autoImplicit false

namespace CheegerColding

open Set
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [MetricSpace X] [ProperSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]

/-- Approximate continuous data on a compact set by a globally smooth
function with compact support. -/
theorem exists_smooth_approx {K : Set X} (hK : IsCompact K)
    (f : X → ℝ) (hf : Continuous f) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : X → ℝ, ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ F ∧ HasCompactSupport F ∧
      ∀ x ∈ K, |F x - f x| ≤ ε := by
  obtain ⟨V, hV, hKV, _⟩ := exists_compact_between hK isOpen_univ (subset_univ K)
  obtain ⟨χ, hχ, h0, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 (m+1)) (n := ⊤) hK.isClosed hKV
  obtain ⟨g, hg, _⟩ := hf.exists_contMDiff_approx (𝓡 (m+1)) ⊤
    (continuous_const (y := ε)) (fun _ => hε)
  refine ⟨fun x => χ x * g x, χ.contMDiff.mul g.contMDiff, ?_, ?_⟩
  · apply hV.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hV.isClosed
    intro x hx
    by_contra h
    exact hx (by simp only [h0 x h, zero_mul])
  · intro x hx
    dsimp only
    rw [hχ.self_of_nhdsSet x hx, one_mul, ← Real.dist_eq]
    exact (hg x).le

end CheegerColding
