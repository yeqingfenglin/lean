import CheegerColding.Packing
import CheegerColding.MetricExtraction
import CheegerColding.PointedGHRicci

/-! # Pointed compactness for complete manifolds with a lower Ricci bound -/

noncomputable section
set_option autoImplicit false
open Filter Metric
open scoped Topology

namespace CheegerColding

variable {m : ℕ} {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {k : ℕ → ℝ}

/-- A common lower Ricci bound suffices, with no diameter or volume
restriction. The limit is proper and geodesic. -/
theorem ricci_compactness (p : ∀ i, X i) (M : ∀ i, RicciModel m (k i) (X i))
    {K : ℝ} (hk : ∀ i, k i ≤ K) :
    ∃ (φ : ℕ → ℕ) (Y : Type) (_ : MetricSpace Y) (o : Y), StrictMono φ ∧
      ProperSpace Y ∧ HasSegments Y ∧
      Nonempty (PointedLimit o (fun i => X (φ i)) (fun i => p (φ i))) := by
  obtain ⟨φ,Y,d,o,hφ,hY,⟨L⟩⟩ := exists_pointed_limit_of_nets (ricci_uniform_nets p M hk)
  let _ : ProperSpace Y := hY
  exact ⟨φ,Y,d,o,hφ,hY,L.hasSegments (fun i => (M (φ i)).hasSegments),⟨L⟩⟩

end CheegerColding
