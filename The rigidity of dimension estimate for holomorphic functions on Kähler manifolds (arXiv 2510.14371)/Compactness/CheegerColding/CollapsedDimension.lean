import CheegerColding.CollapsedStep
import CheegerColding.RadialBad
import CheegerColding.EuclideanDensity

/-!
# Hausdorff dimension of a collapsed limit at infinity

If a moving limit has dimension greater than m, blow up successively
off the horizontal slice while retaining dimension greater than m.
At each stage a line in the residual factor increases the Euclidean
rank. Rank m+1 contradicts collapse by Euclidean volume convergence.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding.BlowDown

variable {m k : ℕ} {X : Type*} [MetricSpace X] {p : X}
    {Y : Type} [MetricSpace Y] [ProperSpace Y]

/-- Increase the Euclidean rank using a new set of centers at each
precision. The dimension margin can decrease from one step to the next. -/
theorem MovingLimit.increase_rank {o : Model k Y} (h : MovingLimit p o)
    (M : RicciModel m 0 X) (hm : 0 < m) (hk : k ≤ m)
    (hbig : (m:ℝ≥0∞) < dimH (univ : Set (Model k Y))) :
    ∃ (W : Type) (_ : MetricSpace W) (_ : ProperSpace W) (w : Model (k+1) W),
      MovingLimit p w ∧ (m:ℝ≥0∞) < dimH (univ : Set (Model (k+1) W)) := by
  let _ : ProperSpace (Model k Y) := proper_product
  obtain ⟨d,hd,hD⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hbig
  have hd' : (m:ℝ) < d := by exact_mod_cast hd
  obtain ⟨a,R,ha,hR,hA⟩ := large_residual_annulus o hk hd' hD
  obtain ⟨B,dB,N,c,⟨F⟩⟩ := h.ricci_limit M
  let _ : ∀ i, MetricSpace (B i) := dB
  exact h.increase_of_extensions M hm ha hR hd' (fun _ hL =>
    F.large_extension_set N o hd' hA hL)

private def zeroFactor (Z : Type) [MetricSpace Z] : Z ≃ᵢ Model 0 Z where
  toFun z := WithLp.toLp 2 (0,z)
  invFun x := x.snd
  left_inv _ := rfl
  right_inv x := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext (Subsingleton.elim _ _) rfl
  isometry_toFun := second_isometry _

variable {o q : Y}

/-- A Euclidean tangent of the full real dimension would imply the
same Hausdorff dimension for every nonempty open set in the limit. -/
theorem MovingLimit.rank_lt_of_dimension (h : MovingLimit p o) (M : RicciModel m 0 X)
    (hm : 0 < m) (hsmall : dimH (univ : Set Y) ≤ (m:ℝ≥0∞))
    (hk : k ≤ m+1) (ht : TangentAt q (0 : Flat k)) : k < m+1 := by
  refine lt_of_le_of_ne hk ?_
  intro he
  subst k
  obtain ⟨B,dB,N,c,⟨L⟩⟩ := h.ricci_limit M
  let _ : ∀ i, MetricSpace (B i) := dB
  let _ : ∀ i, MeasurableSpace (B i) := fun i => borel (B i)
  let _ : ∀ i, BorelSpace (B i) := fun _ => ⟨rfl⟩
  obtain ⟨T⟩ := ht.pointed
  obtain ⟨v,hv,hn⟩ := T.noncollapse L hm N (K:=0) (fun _ => le_rfl) (IsometryEquiv.refl _)
  rw [L.dimension_of_noncollapse N (K:=0) (fun _ => le_rfl)
    hv hn isOpen_univ ⟨o,mem_univ _⟩] at hsmall
  exact Nat.not_succ_le_self m (by exact_mod_cast hsmall)

variable [MeasurableSpace X] [BorelSpace X]

/-- The dimension bound holds for the whole space and is stable
under the controlled changes of center in a moving limit. -/
theorem MovingLimit.collapsed_dimension (h : MovingLimit p o)
    (M : RicciModel m 0 X) (hm : 0 < m) (hz : asymptoticRatio M p = 0) :
    dimH (univ : Set Y) ≤ (m:ℝ≥0∞) := by
  by_contra! hbig
  have rank (j : ℕ) (hj : j ≤ m+1) :
      ∃ (W : Type) (_ : MetricSpace W) (_ : ProperSpace W) (w : Model j W),
        MovingLimit p w ∧ (m:ℝ≥0∞) < dimH (univ : Set (Model j W)) := by
    induction j with
    | zero =>
      exact ⟨Y,inferInstance,inferInstance,_,h.isometry (zeroFactor Y) rfl,
        hbig.trans_eq (zeroFactor Y).dimH_univ⟩
    | succ j ih =>
      obtain ⟨W,dW,hW,w,hw,hhi⟩ := ih (by omega)
      exact hw.increase_rank M hm (by omega) hhi
  obtain ⟨W,dW,hW,w,hw,_⟩ := rank (m+1) le_rfl
  let _ : MetricSpace W := dW
  let _ : ProperSpace W := hW
  let _ : ProperSpace (Model (m+1) W) := proper_product
  exact hw.no_full_factor M hm hz ⟨W,dW,⟨IsometryEquiv.refl _⟩⟩

/-- The Hausdorff dimension bound used at the beginning of Section 4.1. -/
theorem AtInfinity.collapsed_dimension (h : AtInfinity p o)
    (M : RicciModel m 0 X) (hm : 0 < m) (hz : asymptoticRatio M p = 0) :
    dimH (univ : Set Y) ≤ (m:ℝ≥0∞) :=
  h.moving.collapsed_dimension M hm hz

end CheegerColding.BlowDown
