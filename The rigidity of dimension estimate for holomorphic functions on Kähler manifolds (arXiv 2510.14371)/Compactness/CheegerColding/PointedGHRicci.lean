import CheegerColding.PointedGH
import CheegerColding.RicciLimit

/-! # Closed-ball convergence for pointed limits of complete Ricci models -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CheegerColding

open Filter Metric GromovHausdorff
open scoped Topology

variable {m : ℕ}

/-- Intrinsic completeness supplies the compactness of closed balls. -/
theorem RicciModel.proper {k : ℝ} {X : Type*} [MetricSpace X] (M : RicciModel m k X) :
    ProperSpace X := by
  let _ := M.connected
  let _ := M.charts
  let _ := M.smooth
  exact proper_of_complete M.complete M.intrinsic

namespace PointedLimit

variable {Y : Type*} [MetricSpace Y] [ProperSpace Y] {o : Y}
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {p : ∀ i, X i}
  (L : PointedLimit o X p) {k : ℕ → ℝ} {R ε : ℝ}

include L

theorem ricci_ballCorrespondence (M : ∀ i, RicciModel m (k i) (X i))
    (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ C : X i → Y → Prop, BallCorrespondence (p i) o R ε C :=
  L.ballCorrespondence (L.hasSegments fun i => (M i).hasSegments) hR hε

/-- No separate properness or segment hypotheses on the sources are needed. -/
theorem ricci_ghDist_tendsto (M : ∀ i, RicciModel m (k i) (X i)) (hR : 0 < R) :
    letI : ∀ i, ProperSpace (X i) := fun i => (M i).proper
    letI : Nonempty (closedBall o R) := (nonempty_closedBall.mpr hR.le).to_subtype
    letI : ∀ i, Nonempty (closedBall (p i) R) :=
      fun _ => (nonempty_closedBall.mpr hR.le).to_subtype
    Tendsto (fun i => ghDist (closedBall (p i) R) (closedBall o R)) atTop (𝓝 0) := by
  let : ∀ i, ProperSpace (X i) := fun i => (M i).proper
  exact L.ghDist_tendsto (L.hasSegments fun i => (M i).hasSegments) hR

end PointedLimit
end CheegerColding
