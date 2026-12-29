import CheegerColding.DeepHalf
import Mathlib.Topology.UrysohnsLemma

/-!
# Gluing a local coordinate system into an ambient approximation
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

open scoped NNReal

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (m+1))
local notation "V" => EuclideanSpace ℝ (Fin m)
variable {X : Type*} [MetricSpace X] {o : X} {r : ℝ} {s : EuclideanSpace ℝ (Fin (m+1)) → X}
  {F U : X → EuclideanSpace ℝ (Fin (m+1))}

theorem CappedMap.glue (h : CappedMap o r s F) (hr : 2 ≤ r) (hs : s 0 = o)
    (hU : Continuous U) (hc : ∀ x ∈ ball o (1/2), dist (U x) (F x) ≤ 3/256) :
    ∃ W : X → E, Continuous W ∧ EqOn W U (ball o (1/8)) ∧
      (∀ x ∈ ball o (1/32), ‖W x‖ ≤ 3/64) ∧
      ∀ x ∈ closedBall o (2*r), dist x o ≤ ‖W x‖ + 1/64 ∧ W x 0 ≤ r + 1/64 := by
  obtain ⟨β,h₀,h₁,hβ⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_ball (x := o) (ε := 1/2)).isClosed_compl
    (isClosed_closedBall (x := o) (ε := 1/8))
    (disjoint_compl_left.mono_right (closedBall_subset_ball (by norm_num)))
  let W (x : X) := F x + β x • (U x - F x)
  have hnear : EqOn W U (ball o (1/8)) := by
    intro x hx
    have he : β x = 1 := h₁ (ball_subset_closedBall hx)
    simp [W,he]
  have hclose (x : X) : dist (W x) (F x) ≤ 3/256 := by
    by_cases hx : x ∈ ball o (1/2)
    · rw [dist_eq_norm,show W x - F x = β x • (U x - F x) from add_sub_cancel_left _ _,
        norm_smul,Real.norm_eq_abs,abs_of_nonneg (hβ x).1,← dist_eq_norm]
      exact (mul_le_of_le_one_left dist_nonneg (hβ x).2).trans (hc x hx)
    · have he : β x = 0 := h₀ hx
      norm_num [W,he]
  have nb (u v : E) : ‖u‖ ≤ ‖v‖ + dist u v := by
    simpa [add_comm] using dist_triangle u v 0
  refine ⟨W,h.1.add (β.continuous.smul (hU.sub h.1)),hnear,?_,?_⟩
  · intro x hx
    have hx' : x ∈ closedBall o (2*r) := ball_subset_closedBall
      (ball_subset_ball (by linarith) hx)
    have h' := (h.2 x hx').2.2 0 (mem_closedBall_self zero_le_one)
    rw [hs,dist_zero_right] at h'
    linarith only [h',nb (W x) (F x),hclose x,mem_ball.mp hx]
  · intro x hx
    obtain ⟨h₁,h₂,_⟩ := h.2 x hx
    constructor
    · linarith only [h₁,nb (F x) (W x),hclose x,dist_comm (F x) (W x)]
    · linarith only [h₂,first_le_dist (W x) (F x),hclose x]

end CheegerColding