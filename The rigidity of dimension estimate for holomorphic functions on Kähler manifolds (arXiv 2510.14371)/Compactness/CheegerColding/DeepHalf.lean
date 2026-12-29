import CheegerColding.HalfCoordinates
import CheegerColding.ContinuousInverse
import CheegerColding.PointedDiagonal

/-!
# Interior observers in the half-space

In the moving coordinates the first component increases towards the
boundary. On a ball extending past that boundary it remains bounded
above, while the radius still agrees with the ambient Euclidean norm.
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

variable {d : ℕ → ℝ} {r : ℝ}

/-- A continuous map on the whole space. The first two estimates are
needed only on the indicated ball. The last estimate links the map
to a given sampling function near the center. -/
def CappedMap {Y : Type*} [MetricSpace Y] (o : Y) (r : ℝ) (s : E → Y) (F : Y → E) : Prop :=
  Continuous F ∧ ∀ x ∈ closedBall o (2*r),
    dist x o ≤ ‖F x‖ + 1/256 ∧ F x 0 ≤ r + 1/256 ∧
    ∀ y ∈ closedBall (0:E) 1, dist (F x) y ≤ dist x (s y) + 1/256

namespace HalfSpace

def deep (m : ℕ) {d : ℕ → ℝ} (ht : Tendsto d atTop atTop) :
    PointedLimit (0 : EuclideanSpace ℝ (Fin (m+1))) (fun _ => HalfSpace m)
      (fun i => sample (d i) 0) where
  sample i := sample (d i)
  base _ := rfl
  distortion R _ ε hε := by
    filter_upwards [ht.eventually (eventually_ge_atTop R)] with i hi x hx y hy
    have hb (z : EuclideanSpace ℝ (Fin (m+1))) (hz : z ∈ closedBall 0 R) : ‖z‖ ≤ d i :=
      (mem_closedBall_zero_iff.mp hz).trans hi
    rw [← (isometry (m := m) (d i)).dist_eq,embed_sample (hb _ hx),embed_sample (hb _ hy)]
    simpa using hε.le
  dense R hR ε hε := by
    filter_upwards [ht.eventually (eventually_ge_atTop R)] with i hi y hy
    have hn : ‖embed (d i) y‖ ≤ R := by
      rw [mem_closedBall,← (isometry (m := m) (d i)).dist_eq,embed_center (hR.le.trans hi),
        dist_zero_right] at hy
      exact hy
    refine ⟨embed (d i) y,mem_closedBall_zero_iff.mpr (by linarith),?_⟩
    rw [← (isometry (m := m) (d i)).dist_eq,embed_sample (hn.trans hi),dist_self]
    exact hε.le

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {p : ∀ i, X i}
  {o : HalfSpace m}

theorem capped (L : PointedLimit o X p) (hr : 2 ≤ r) :
    ∀ᶠ j in atTop, ∃ F : X j → E, CappedMap (L.sample j (sample r 0)) r
      (L.sample j ∘ sample r) F := by
  let A := L.recenter (sample r 0)
  have hr' : 0 ≤ r := by linarith
  filter_upwards [A.continuous_inverse (isometry r) (by linarith : 0 < 2*r)
    (by norm_num : (0:ℝ) < 1/256)] with j hj
  obtain ⟨F,hF,hh⟩ := hj
  refine ⟨F,hF,fun x hx => ?_⟩
  obtain ⟨⟨z,hz⟩,h⟩ := hh x hx
  have h₀ := h (sample r 0) (mem_closedBall_self (by linarith))
  rw [A.base,embed_center hr',dist_zero_right] at h₀
  refine ⟨by linarith only [(abs_le.mp h₀).1],
    by linarith only [first_le_dist (F x) (embed r z),hz,first_le r z],?_⟩
  intro y hy
  have hy' : ‖y‖ ≤ r := (mem_closedBall_zero_iff.mp hy).trans (by linarith)
  have hmem : sample r y ∈ closedBall (sample r 0) (2*r) := by
    rw [mem_closedBall,← (isometry r).dist_eq,embed_sample hy',embed_center hr',dist_zero_right]
    linarith
  have h' := h _ hmem
  rw [embed_sample hy'] at h'
  exact sub_le_iff_le_add'.mp (abs_le.mp h').2

theorem diagonal_capped (L : PointedLimit o X p) (hd : ∀ i, 2 ≤ d i)
    (ht : Tendsto d atTop atTop) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧
      ∃ (q : ∀ i, X (n i)) (P : PointedLimit (0:E) (fun i => X (n i)) q),
        ∀ i, ∃ F : X (n i) → E, CappedMap (q i) (d i) (P.sample i) F := by
  let A (i : ℕ) := L.recenter (sample (d i) 0)
  obtain ⟨n,hn,P,he⟩ := (deep m ht).diagonal_with_sample (Z := fun _ => X) A
    (fun i => (eventually_ge_atTop i).and (capped L (hd i)))
  refine ⟨n,tendsto_atTop_mono (fun i => (hn i).1) tendsto_id,_,P,fun i => ?_⟩
  rw [show P.sample i = L.sample (n i) ∘ sample (d i) from funext (he i)]
  exact (hn i).2

end HalfSpace
end CheegerColding