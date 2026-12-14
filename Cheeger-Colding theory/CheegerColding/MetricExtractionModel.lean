import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Limits of countable distance matrices

The spaces may vary with the sequence index. A single subsequence works
for all pairs of labels. Taking the separated completion identifies
labels whose mutual distance tends to zero. Uniformly finite nets on
the approximating spaces then prove properness of this completion.
-/

noncomputable section
set_option autoImplicit false

namespace CheegerColding.MetricExtraction

open Filter Metric Set UniformSpace
open scoped Topology

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {ι : Type}

/-- Record a finite net with at most N points by exactly N labels, using
the center as padding. -/
theorem label_net {Z : Type*} [MetricSpace Z] {p : Z} {R ε : ℝ} {N : ℕ}
    (hR : 0 < R) {S : Finset Z} (hS : S.card ≤ N)
    (hb : ∀ z ∈ S, dist z p ≤ R)
    (hc : ∀ x ∈ closedBall p R, ∃ z ∈ S, dist x z ≤ ε) :
    ∃ u : Fin N → Z, (∀ a, dist (u a) p ≤ R) ∧
      ∀ x, dist x p ≤ R → ∃ a, dist x (u a) ≤ ε := by
  let u (a : Fin N) := if h : a.val < S.card then (S.equivFin.symm ⟨a.val, h⟩).val else p
  refine ⟨u, ?_, ?_⟩
  · intro a
    unfold u
    split
    · exact hb _ (Subtype.property _)
    · rw [dist_self]
      exact hR.le
  · intro x hx
    obtain ⟨z, hz, hxz⟩ := hc x (mem_closedBall.mpr hx)
    let b := S.equivFin ⟨z, hz⟩
    refine ⟨⟨b.val, lt_of_lt_of_le b.isLt hS⟩, ?_⟩
    unfold u
    rw [dif_pos b.isLt]
    change dist x (S.equivFin.symm (S.equivFin ⟨z, hz⟩)).val ≤ ε
    rw [Equiv.symm_apply_apply]
    exact hxz

/-- Compactness of the product of the distance intervals gives a
simultaneous limit for all pairs of labels. -/
theorem matrix_model [Countable ι] (p : ∀ i, X i) (u : ∀ i, ι → X i)
    (hb : ∀ a, ∃ C : ℝ, ∀ i, dist (u i a) (p i) ≤ C) :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompleteSpace Z) (v : ι → Z),
      DenseRange v ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ a b,
        Tendsto (fun i => dist (u (φ i) a) (u (φ i) b)) atTop (𝓝 (dist (v a) (v b))) := by
  choose C hC using hb
  let M (i : ℕ) (a : ι × ι) := dist (u i a.1) (u i a.2)
  have hK := isCompact_univ_pi (fun a : ι × ι => isCompact_closedBall (0 : ℝ) (C a.1 + C a.2))
  obtain ⟨D, _, φ, hφ, ht⟩ := hK.tendsto_subseq (x := M) (by
    intro i a _
    have hle := dist_triangle (u i a.1) (p i) (u i a.2)
    rw [dist_comm (p i)] at hle
    unfold M
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact hle.trans (add_le_add (hC a.1 i) (hC a.2 i)))
  have hd (a b : ι) : Tendsto (fun i => dist (u (φ i) a) (u (φ i) b))
      atTop (𝓝 (D (a,b))) := tendsto_pi_nhds.mp ht (a,b)
  let : PseudoMetricSpace ι := {
    dist := fun a b => D (a,b)
    dist_self := fun a => tendsto_nhds_unique (hd a a) (by simp)
    dist_comm := fun a b => tendsto_nhds_unique (hd a b) (by simpa only [dist_comm] using hd b a)
    dist_triangle := fun a b c => le_of_tendsto_of_tendsto' (hd a c) ((hd a b).add (hd b c))
      (fun i => dist_triangle _ _ _) }
  refine ⟨Completion ι, inferInstance, inferInstance, (↑), Completion.denseRange_coe,
    φ, hφ, fun a b => ?_⟩
  rw [Completion.dist_eq]
  exact hd a b

variable {Z : Type*} [MetricSpace Z] {u : ∀ i, ι → X i} {v : ι → Z} {o : ι}

/-- Transfer a net on slightly larger balls to the completed limit. -/
theorem net_in_limit {J : Type} [Finite J] {R δ : ℝ} (hv : DenseRange v)
    (hlim : ∀ a b, Tendsto (fun i => dist (u i a) (u i b)) atTop (𝓝 (dist (v a) (v b))))
    (hδ : 0 < δ) (hd : δ ≤ 1) (e : J → ι)
    (hnet : ∀ i x, dist x (u i o) ≤ R+1 → ∃ a, dist x (u i (e a)) ≤ δ) :
    ∀ z, dist z (v o) ≤ R → ∃ a, dist z (v (e a)) ≤ 2*δ := by
  intro z hz
  obtain ⟨b,hb⟩ := Metric.denseRange_iff.mp hv z δ hδ
  have hb' : dist (v b) (v o) < R+1 := by
    rw [dist_comm] at hb
    linarith only [dist_triangle (v b) z (v o), hb, hz, hd]
  by_contra! hn
  have hfar : ∀ᶠ i in atTop, ∀ a, δ < dist (u i b) (u i (e a)) := by
    refine eventually_all.mpr fun a => (hlim b (e a)).eventually (lt_mem_nhds ?_)
    linarith only [dist_triangle z (v b) (v (e a)), hb, hn a]
  obtain ⟨i, hi, hfar'⟩ := (((hlim b o).eventually (gt_mem_nhds hb')).and hfar).exists
  obtain ⟨a, ha⟩ := hnet i (u i b) hi.le
  exact (hfar' a).not_ge ha

/-- The completion is proper without any completeness assumption on the
approximating spaces. -/
theorem proper [CompleteSpace Z] (hv : DenseRange v)
    (hlim : ∀ a b, Tendsto (fun i => dist (u i a) (u i b)) atTop (𝓝 (dist (v a) (v b))))
    (hnets : ∀ R δ : ℝ, 0 < δ → ∃ (N : ℕ) (e : Fin N → ι),
      ∀ i x, dist x (u i o) ≤ R → ∃ a, dist x (u i (e a)) ≤ δ) :
    ProperSpace Z := by
  constructor
  intro z R
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨Metric.totallyBounded_iff.mpr ?_,
    isClosed_closedBall.isComplete⟩
  intro ε hε
  let δ := min 1 (ε/4)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨N, e, hnet⟩ := hnets (R + dist z (v o) + 1) δ hδ
  have hcover := net_in_limit hv hlim hδ (show δ ≤ 1 from min_le_left ..) e hnet
  refine ⟨range (v ∘ e), finite_range _, fun w hw => ?_⟩
  obtain ⟨a, ha⟩ := hcover w ((dist_triangle w z (v o)).trans
    (add_le_add_left (mem_closedBall.mp hw) _))
  exact mem_iUnion₂.mpr ⟨_, mem_range_self a, mem_ball.mpr
    (show dist w (v (e a)) < ε by linarith only [ha, hε, show δ ≤ ε/4 from min_le_right ..])⟩

end CheegerColding.MetricExtraction
