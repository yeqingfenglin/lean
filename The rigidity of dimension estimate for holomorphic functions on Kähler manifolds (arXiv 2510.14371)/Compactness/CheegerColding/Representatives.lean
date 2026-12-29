import CheegerColding.BorelInverse

/-!
# Moving points along a common ultrafilter in a proper pointed limit

The labels of any number of bounded moving points can be chosen using
the same ultrafilter. Distances to all fixed labels converge jointly.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding.PointedLimit

variable {Y : Type*} [MetricSpace Y] {o : Y}
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {p : ∀ i, X i}
  {U : Ultrafilter ℕ} {x y : Y} {z w : ∀ i, X i}

def Represents (L : PointedLimit o X p) (U : Ultrafilter ℕ) (z : ∀ i, X i) (x : Y) :=
  Tendsto (fun i => dist (z i) (L.sample i x)) U (𝓝 0)

variable {L : PointedLimit o X p}

theorem represents_sample (L : PointedLimit o X p) (U : Ultrafilter ℕ) (x : Y) :
    L.Represents U (fun i => L.sample i x) x := by
  simp [Represents]

theorem represents_base (L : PointedLimit o X p) (U : Ultrafilter ℕ) :
    L.Represents U p o := by
  simp [Represents,L.base]

theorem Represents.dist_limit (hz : L.Represents U z x) (hw : L.Represents U w y)
    (hU : (U : Filter ℕ) ≤ atTop) :
    Tendsto (fun i => dist (z i) (w i)) U (𝓝 (dist x y)) := by
  have he := (L.dist_tendsto x y).mono_left hU
  unfold Represents at hz hw
  have hd := hz.add hw
  have h₁ := he.sub hd
  have h₂ := he.add hd
  simp only [add_zero,sub_zero] at h₁ h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂
  · intro i
    change dist (L.sample i x) (L.sample i y) - _ ≤ _
    linarith only [dist_triangle4 (L.sample i x) (z i) (w i) (L.sample i y),
      dist_comm (L.sample i x) (z i)]
  · intro i
    change _ ≤ dist (L.sample i x) (L.sample i y) + _
    linarith only [dist_triangle4 (z i) (L.sample i x) (L.sample i y) (w i),
      dist_comm (L.sample i y) (w i)]

theorem represents_bounded [ProperSpace Y] (L : PointedLimit o X p)
    (hU : (U : Filter ℕ) ≤ atTop) (z : ∀ i, X i) {R : ℝ} (hR : 0 < R)
    (hz : ∀ᶠ i in U, dist (z i) (p i) ≤ R) : ∃ x : Y, L.Represents U z x := by
  let _ := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  let _ : ∀ i, MeasurableSpace (X i) := fun i => borel (X i)
  let _ : ∀ i, BorelSpace (X i) := fun i => ⟨rfl⟩
  obtain ⟨A⟩ := L.exists_borelInverse
  let f := fun i => A.pull i (z i)
  have hi : ∀ᶠ i in U, z i ∈ closedBall (p i) (A.radius i) := by
    filter_upwards [hz,(A.grows.eventually (eventually_ge_atTop R)).filter_mono hU] with i h h'
    exact mem_closedBall.mpr (h.trans h')
  have hm : ∀ᶠ i in U, f i ∈ closedBall o (R+1) := by
    filter_upwards [hz,hi,(A.tracks R hR 1 zero_lt_one).filter_mono hU] with i h hi' ht
    have hu := ht (z i) hi' o (mem_closedBall_self hR.le)
    rw [L.base] at hu
    exact mem_closedBall.mpr (by unfold f; linarith only [(abs_le.mp hu).2,h])
  obtain ⟨x,hx,ht⟩ := (isCompact_closedBall o (R+1)).ultrafilter_le_nhds' (U.map f) hm
  have hx' : Tendsto f U (𝓝 x) := ht
  refine ⟨x,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [hi,(A.tracks (R+1) (by positivity) _ (half_pos hε)).filter_mono hU,
    hx'.eventually (ball_mem_nhds _ (half_pos hε))] with i h h' h''
  have he := (abs_le.mp (h' (z i) h x hx)).1
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  have hd : dist (A.pull i (z i)) x < ε/2 := mem_ball.mp h''
  linarith only [he,hd]

end CheegerColding.PointedLimit
