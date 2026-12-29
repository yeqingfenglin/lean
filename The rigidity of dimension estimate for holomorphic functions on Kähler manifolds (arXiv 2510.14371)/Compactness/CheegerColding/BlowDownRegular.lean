import CheegerColding.BlowDownGeometry
import CheegerColding.RegularRank

/-!
# Regular points on moving limits at infinity

The same point works for every tangent sequence, including in the
collapsed case. The Euclidean dimension is fixed at that point.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding.BlowDown

universe u
variable {m : ℕ} {X : Type u} [MetricSpace X] {p : X}
    {Z : Type*} [MetricSpace Z] {o : Z}

/-- Every nonempty open subset contains a point at which all tangents are
Euclidean of the same dimension, with an actual tangent realizing it. -/
theorem MovingLimit.regular_in_open [ProperSpace Z] (h : MovingLimit p o)
    (M : RicciModel m 0 X) (hm : 0 < m) {U : Set Z} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ q ∈ U, ∃ j ≤ m+1, TangentAt q (0 : Flat j) ∧
      ∀ (Y : Type) [MetricSpace Y] [ProperSpace Y] (y : Y), TangentAt q y →
        ∃ e : Y ≃ᵢ Flat j, e y = 0 := by
  obtain ⟨W,d,N,c,⟨L⟩⟩ := h.ricci_limit M
  let _ : ∀ i, MetricSpace (W i) := d
  let _ : ∀ i, MeasurableSpace (W i) := fun i => borel (W i)
  let _ : ∀ i, BorelSpace (W i) := fun _ => ⟨rfl⟩
  let _ : MeasurableSpace Z := borel Z
  let _ : BorelSpace Z := ⟨rfl⟩
  obtain ⟨φ,μ,hφ,⟨H⟩,_,hp,_⟩ := L.renormalized_volume N (K := 0) (fun _ => le_rfl)
  have hr := MeasuredLimit.ae_regular_rank hm (fun i => N (φ i)) (K := 0)
    (fun _ => le_rfl) (fun i => unit_weight_ne_top N c (φ i)) H
  obtain ⟨q,hq,j,hj,_,ht,hreg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hU.measure_pos μ hne).ne' (ae_restrict_of_ae hr)
  refine ⟨q,hq,j,hj,tangentAt_iff.mpr ht,?_⟩
  intro Y _ _ y A
  obtain ⟨A'⟩ := A.pointed
  obtain ⟨e⟩ := hreg Y y A'
  refine ⟨e.trans (IsometryEquiv.addRight (-e y)),?_⟩
  change e y + -e y = 0
  exact add_neg_cancel _

/-- The regular-point hypothesis in the Kähler dimension argument. -/
theorem hasRegularPointAtInfinity (M : RicciModel m 0 X) (hm : 0 < m) (p : X) :
    HasRegularPointAtInfinity p := by
  intro Z _ _ o h
  obtain ⟨q,_,j,_,_,hj⟩ := h.moving.regular_in_open M hm isOpen_univ ⟨o,mem_univ _⟩
  refine ⟨q,fun Y _ _ y A => ?_⟩
  obtain ⟨e,he⟩ := hj Y y A
  exact ⟨j,e,he⟩

end CheegerColding.BlowDown
