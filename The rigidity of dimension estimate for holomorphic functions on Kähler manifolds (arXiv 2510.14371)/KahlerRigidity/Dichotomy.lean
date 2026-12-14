import KahlerRigidity.Biholomorphic
import KahlerRigidity.Taylor
import KahlerRigidity.Euclidean

/-! # The first threshold and the Euclidean equality case -/

noncomputable section
namespace KahlerRigidity
open scoped Manifold

variable {n d : ℕ} {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [ChartedSpace (Fin n → ℂ) X] [ChartedSpace (Fin n → ℂ) Y]

/-- A centered biholomorphic isometry from Euclidean space, expressed in
standard complex coordinates on the domain and its inverse. -/
def FlatAt (n : ℕ) {Y : Type*} [MetricSpace Y] [ChartedSpace (Fin n → ℂ) Y] (p : Y) :=
  ∃ E : EuclideanSpace ℂ (Fin n) ≃ᵢ Y, E 0 = p ∧
    MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
      (fun z : Fin n → ℂ => E (WithLp.toLp 2 z)) ∧
    MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
      (fun x => WithLp.ofLp (E.symm x))

/-- The reverse implication of the equality statement in Theorem 1.5.
No curvature or covering hypothesis is needed in this direction. -/
theorem FlatAt.dimension {p : Y} (h : FlatAt n p) (d : ℕ) :
    Module.finrank ℂ (O n p d) = N₁ n d := by
  obtain ⟨E,hE,hf,hg⟩ := h
  let L := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).symm
  let e := L.toEquiv.trans E.toEquiv
  have ha (f : Y → ℂ) :
      f ∈ holomorphicAlgebra n ↔ Differentiable ℂ (f ∘ e) := by
    rw [← mdifferentiable_iff_differentiable]
    constructor
    · intro hh
      exact (show MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) f from hh).comp hf
    · intro hh
      have hinv : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) e.symm := hg
      have he : (f ∘ e) ∘ e.symm = f := funext fun y => congrArg f (e.apply_symm_apply y)
      have ht := hh.comp hinv
      rw [he] at ht
      exact ht
  have eq := (polynomialEquiv (holomorphicAlgebra n) e (E.isometry.lipschitz.comp L.lipschitz)
    (L.symm.lipschitz.comp E.symm.isometry.lipschitz) ha d).finrank_eq
  have h₀ : e 0 = p := (congrArg E (map_zero L)).trans hE
  rw [h₀, finrank_degree_le, Fintype.card_fin] at eq
  exact eq.symm

/-- Above the second threshold, the dimension jumps to N₁.
The order estimate on the unsplit cover is derived from the three-circle
comparison in analytic coordinates. Further splittings still require the
geometric splitting theorem and the stated residual chart data. -/
theorem first_dimension_dichotomy
    {π : X → Y} (hcov : IsCoveringMap π)
    (hπ : ∀ a b, dist (π a) (π b) ≤ dist a b) (hr : RealizesDistances π)
    (hh : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) π)
    (hs : HasHolomorphicSheets n π)
    {q : X} (hn : 0 < n) (hd : 1 ≤ d)
    (c : AnalyticCoordinates (Fin n) (holomorphicAlgebra n) q)
    (hc : ThreeCircle q (holomorphicAlgebra n))
    (split : ∀ k < n, ∀ C : ProductCoordinates (holomorphicAlgebra n) q n k,
      C.HasExtremal → Nonempty (ProductCoordinates (holomorphicAlgebra n) q n (k+1)))
    (hcharts : ∀ C : ProductCoordinates (holomorphicAlgebra n) q n n,
      MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (fullChart C) ∧
      HasHolomorphicSheets n (fullChart C)) :
    (Module.finrank ℂ (O n (π q) d) ≤ N₂ n d ∧ ¬FlatAt n (π q)) ∨
    (Module.finrank ℂ (O n (π q) d) = N₁ n d ∧ FlatAt n (π q)) := by
  rcases le_or_gt (Module.finrank ℂ (O n (π q) d)) (N₂ n d) with h | h
  · refine Or.inl ⟨h, fun he => ?_⟩
    rw [he.dimension d] at h
    exact (second_lt_first hn hd).not_ge h
  · have he : FlatAt n (π q) :=
      biholomorphic_isometry hcov hπ hr hh hs hn hd (c.orderBound hc) split hcharts h
    exact Or.inr ⟨he.dimension d,he⟩

end KahlerRigidity
