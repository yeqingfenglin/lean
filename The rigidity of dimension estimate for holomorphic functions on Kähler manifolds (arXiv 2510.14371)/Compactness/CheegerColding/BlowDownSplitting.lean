import CheegerColding.BlowDownGeometry
import CheegerColding.BlowDownResidual
import CheegerColding.Splitting

/-!
# Residual lines split in arbitrary moving limits at infinity
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding.BlowDown

universe u
variable {m : ℕ} {X : Type u} [MetricSpace X] {p : X}
    {Z : Type*} [MetricSpace Z] {o : Z}

theorem MovingLimit.splits_lines [ProperSpace Z] (h : MovingLimit p o)
    (M : RicciModel m 0 X) (hm : 0 < m) : SplitsLines Z := by
  obtain ⟨W,d,N,c,⟨L⟩⟩ := h.ricci_limit M
  let _ : ∀ i, MetricSpace (W i) := d
  intro γ hγ
  obtain ⟨e,he,_⟩ := L.splitting hm N tendsto_const_nhds hγ
  exact ⟨e,he⟩

/-- A residual line in any Euclidean product at infinity splits with
its marked point mapped to the origin of the real line. -/
theorem splitsResidualLines (M : RicciModel m 0 X) (hm : 0 < m) (p : X) :
    SplitsResidualLines p := by
  intro k T _ _ o h l hl ho
  let _ : ProperSpace (Model k T) := proper_product
  obtain ⟨Y,d,hY,y,e,he⟩ := split_factor (h.splits_lines M hm) (0 : Flat k) hl
  exact ⟨Y,d,hY,y,e,by rwa [← ho]⟩

end CheegerColding.BlowDown
