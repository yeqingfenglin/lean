import CheegerColding.VolumeGrowth
import CheegerColding.RicciLimit

/-! # Uniform metric packing for Ricci lower bounds, including collapse -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Metric Set PoincareMT
open scoped Manifold ContDiff Bundle ENNReal
namespace CheegerColding

variable {X : Type*} [MetricSpace X]

/-- Stop a greedy construction as soon as the packing bound is reached. -/
theorem net_of_packing (p : X) {R ε : ℝ} (hε : 0 < ε) (N : ℕ)
    (hpack : ∀ S : Finset X, (∀ z ∈ S, dist z p ≤ R) →
      (∀ z ∈ S, ∀ w ∈ S, z ≠ w → ε < dist z w) → S.card ≤ N) :
    ∃ S : Finset X, S.card ≤ N ∧ (∀ z ∈ S, dist z p ≤ R) ∧
      ∀ x ∈ closedBall p R, ∃ z ∈ S, dist x z ≤ ε := by
  classical
  by_contra h
  have hex (j : ℕ) : ∃ S : Finset X, S.card = j ∧ (∀ z ∈ S, dist z p ≤ R) ∧
      ∀ z ∈ S, ∀ w ∈ S, z ≠ w → ε < dist z w := by
    induction j with
    | zero => exact ⟨∅,by simp⟩
    | succ j ih =>
      obtain ⟨S,hS,hs,hsep⟩ := ih
      have hmiss : ¬∀ x ∈ closedBall p R, ∃ z ∈ S, dist x z ≤ ε :=
        fun hc => h ⟨S,hpack S hs hsep,hs,hc⟩
      push Not at hmiss
      obtain ⟨x,hx,hfar⟩ := hmiss
      have hxS : x ∉ S := fun hxs => (dist_self x ▸ hfar x hxs : ε < 0).not_ge hε.le
      refine ⟨insert x S,by rw [Finset.card_insert_of_notMem hxS,hS],?_,?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl|hz
        · exact mem_closedBall.mp hx
        · exact hs z hz
      · intro z hz w hw hne
        rcases Finset.mem_insert.mp hz with rfl|hz'
        · rcases Finset.mem_insert.mp hw with rfl|hw
          · exact (hne rfl).elim
          · exact hfar _ hw
        · rcases Finset.mem_insert.mp hw with rfl|hw
          · rw [dist_comm]; exact hfar _ hz'
          · exact hsep z hz' w hw hne
  obtain ⟨S,hS,hs,hsep⟩ := hex (N+1)
  have hh := hpack S hs hsep
  rw [hS] at hh
  exact Nat.not_succ_le_self N hh

/-- Each disjoint ball contains at least the same fraction of the total
mass. The common mass may be arbitrarily small. -/
private theorem count_disjoint [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (S : Finset X) {r C : ℝ} {U : Set X} (hC : 0 ≤ C)
    (hpos : 0 < μ U) (hfin : μ U ≠ ⊤)
    (hd : PairwiseDisjoint (↑S : Set X) (fun z => ball z r))
    (hsub : ∀ z ∈ S, ball z r ⊆ U)
    (hvol : ∀ z ∈ S, μ U ≤ ENNReal.ofReal C * μ (ball z r)) :
    (S.card : ℝ) ≤ C := by
  have h : (S.card : ℝ≥0∞) * μ U ≤ ENNReal.ofReal C * μ U := calc
    _ = ∑ _z ∈ S, μ U := by simp
    _ ≤ ∑ z ∈ S, ENNReal.ofReal C * μ (ball z r) := Finset.sum_le_sum hvol
    _ = ENNReal.ofReal C * μ (⋃ z ∈ S, ball z r) := by
      rw [measure_biUnion_finset hd (fun _ _ => measurableSet_ball),Finset.mul_sum]
    _ ≤ _ := mul_le_mul_right (measure_mono (iUnion₂_subset hsub)) _
  have hh := (ENNReal.mul_le_mul_iff_left hpos.ne' hfin).mp h
  simpa [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hh

variable {m : ℕ} {k : ℝ}

/-- The quantitative packing estimate, at real dimension m+1. -/
theorem RicciModel.packing_bound (M : RicciModel m k X) (p : X) {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (S : Finset X) (hs : ∀ z ∈ S, dist z p ≤ R)
    (hsep : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → ε < dist z w) :
    (S.card : ℝ) ≤ growthConstant (m+1) k (3*R) (min R (ε/2)) := by
  let _ := M.connected
  let _ := M.charts
  let _ := M.smooth
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let _ : ProperSpace X := proper_of_complete M.complete M.intrinsic
  let r := min R (ε/2)
  have hr : 0 < r := by unfold r; positivity
  have hrR : r ≤ R := min_le_left _ _
  have h₁ : 0 < M.g.volumeMeasure (ball p (2*R)) :=
    isOpen_ball.measure_pos _ ⟨p,mem_ball_self (by positivity)⟩
  have h₂ : M.g.volumeMeasure (ball p (2*R)) ≠ ⊤ :=
    ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  refine count_disjoint M.g.volumeMeasure S (r := r)
    (growthConstant_nonneg _ _ (by positivity) hr) h₁ h₂ ?_ ?_ ?_
  · intro z hz w hw hne
    refine disjoint_left.mpr fun y hyz hyw => ?_
    linarith only [hsep z hz w hw hne,dist_triangle z y w,dist_comm z y,mem_ball.mp hyz,
      mem_ball.mp hyw,show r ≤ ε/2 from min_le_right _ _]
  · intro z hz
    exact ball_subset_ball' (by linarith [hs z hz])
  · intro z hz
    have hsub : ball p (2*R) ⊆ ball z (3*R) := ball_subset_ball' (by
      linarith only [hs z hz, dist_comm p z])
    refine (measure_mono hsub).trans (volume_growth M.D (by omega) M.complete M.intrinsic
      M.nonneg hr (by linarith) ?_)
    intro x _ v
    simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,neg_mul] using M.ricci x v


/-- Uniform covers at every fixed scale use only a common Ricci bound. -/
theorem ricci_uniform_nets {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {k : ℕ → ℝ}
    (p : ∀ i, X i) (M : ∀ i, RicciModel m (k i) (X i)) {K : ℝ} (hk : ∀ i, k i ≤ K)
    (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i, ∃ S : Finset (X i), S.card ≤ N ∧ (∀ z ∈ S, dist z (p i) ≤ R) ∧
      ∀ x ∈ closedBall (p i) R, ∃ z ∈ S, dist x z ≤ ε := by
  let C := growthConstant (m+1) K (3*R) (min R (ε/2))
  refine ⟨⌈C⌉₊,fun i => net_of_packing (p i) hε _ ?_⟩
  intro S hs hsep
  apply (Nat.cast_le (α := ℝ)).mp
  refine ((M i).packing_bound (p i) hR hε S hs hsep).trans (le_trans ?_ (Nat.le_ceil C))
  unfold C growthConstant
  have := hk i
  gcongr

end CheegerColding
