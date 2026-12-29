import CheegerColding.LinePoles

/-!
# Realizing a convergent distance matrix inside a proper pointed limit

No countability hypothesis on the labels is needed. Compactness of a
product of closed balls provides one common cluster point.
-/

noncomputable section
set_option autoImplicit false
open Metric Set Filter
open scoped Topology
namespace CheegerColding.PointedLimit

variable {Y : Type*} [MetricSpace Y] [ProperSpace Y] {o : Y}
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {p : ∀ i, X i}
  (L : PointedLimit o X p)
include L

omit [ProperSpace Y] in
/-- Pull one moving point back to a bounded sequence of labels. -/
private theorem approximate_label (z : ∀ i, X i) {R : ℝ} (hR : 0 < R)
    (hz : ∀ᶠ i in atTop, dist (z i) (p i) ≤ R) :
    ∃ y : ℕ → Y, (∀ i, y i ∈ closedBall o (R+1)) ∧
      Tendsto (fun i => dist (L.sample i (y i)) (z i)) atTop (𝓝 0) := by
  obtain ⟨n,hn,h⟩ := diagonal_choice (fun i j =>
    ∃ x ∈ closedBall o (R+1), dist (L.sample i x) (z i) ≤ 1/((j:ℝ)+1)) (by
      intro j
      filter_upwards [hz,L.dense R hR (1/((j:ℝ)+1)) (by positivity)] with i hi hdi
      obtain ⟨x,hx,hx'⟩ := hdi (z i) (mem_closedBall.mpr hi)
      exact ⟨x,closedBall_subset_closedBall (by
        gcongr
        exact (div_le_one (by positivity)).mpr (by simp)) hx,hx'⟩)
  have hy (i : ℕ) : ∃ y ∈ closedBall o (R+1),
      (∃ x ∈ closedBall o (R+1), dist (L.sample i x) (z i) ≤ 1/((n i:ℝ)+1)) →
      dist (L.sample i y) (z i) ≤ 1/((n i:ℝ)+1) := by
    by_cases hx : ∃ x ∈ closedBall o (R+1), dist (L.sample i x) (z i) ≤ 1/((n i:ℝ)+1)
    · obtain ⟨x,hx,hd⟩ := hx
      exact ⟨x,hx,fun _ => hd⟩
    · exact ⟨o,mem_closedBall_self (by positivity),fun h => (hx h).elim⟩
  choose y hmem hd using hy
  refine ⟨y,hmem,squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (h.mono fun i hi => hd i hi) ?_⟩
  exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hn

/-- An isometry from a limit of moving configurations, carrying a chosen
label to the basepoint. -/
theorem isometry_of_configurations {A : Type*} [MetricSpace A] (a₀ : A)
    (z : ∀ i, A → X i) (hbase : ∀ i, z i a₀ = p i)
    (hd : ∀ a b, Tendsto (fun i => dist (z i a) (z i b)) atTop (𝓝 (dist a b))) :
    ∃ e : A → Y, Isometry e ∧ e a₀ = o := by
  let R (a : A) := dist a a₀ + 1
  have hx (a : A) := L.approximate_label (fun i => z i a)
    (by unfold R; positivity : 0 < R a) (by
      filter_upwards [(hd a a₀).eventually (gt_mem_nhds (lt_add_one _))] with i hi
      rw [← hbase i]
      exact hi.le)
  choose y hmem hlim using hx
  let u (i : ℕ) (a : A) := y a i
  have hK := isCompact_univ_pi (fun a => isCompact_closedBall o (R a + 1))
  obtain ⟨e,he,hc⟩ := hK.exists_mapClusterPt (f := atTop) (u := u)
    (by
      apply le_principal_iff.mpr
      change ∀ᶠ i in atTop, ∀ a ∈ (univ : Set A), u i a ∈ closedBall o (R a + 1)
      exact Eventually.of_forall fun i a _ => hmem a i)
  obtain ⟨U,hU,ht⟩ := mapClusterPt_iff_ultrafilter.mp hc
  have hev := tendsto_pi_nhds.mp ht
  have hdist (a : A) : Tendsto (fun i => dist (L.sample i (e a)) (z i a)) U (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have he₃ : 0 < ε/3 := by positivity
    filter_upwards [(L.distortion (R a+1) (by unfold R; positivity) _ he₃).filter_mono hU,
      (hev a).eventually (ball_mem_nhds _ he₃),
      ((hlim a).eventually (gt_mem_nhds he₃)).filter_mono hU] with i hi h₁ h₂
    have h₃ := (abs_le.mp (hi _ (he a (mem_univ _)) _ (hmem a i))).2
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
    have h₄ : dist (y a i) (e a) < ε/3 := mem_ball.mp h₁
    linarith only [dist_triangle (L.sample i (e a)) (L.sample i (y a i)) (z i a),
      h₃,h₂,h₄,dist_comm (y a i) (e a)]
  refine ⟨e,Isometry.of_dist_eq (fun a b => ?_),?_⟩
  · have hs := (L.dist_tendsto (e a) (e b)).mono_left hU
    have hz := (hd a b).mono_left hU
    have heq : |dist (e a) (e b) - dist a b| ≤ 0+0 := by
      refine le_of_tendsto_of_tendsto (hs.sub hz).abs ((hdist a).add (hdist b)) ?_
      filter_upwards with i
      rw [abs_le]
      constructor <;> linarith only [
        dist_triangle4 (L.sample i (e a)) (z i a) (z i b) (L.sample i (e b)),
        dist_triangle4 (z i a) (L.sample i (e a)) (L.sample i (e b)) (z i b),
        dist_comm (z i a) (L.sample i (e a)), dist_comm (z i b) (L.sample i (e b))]
    rw [add_zero] at heq
    exact sub_eq_zero.mp (abs_nonpos_iff.mp heq)
  · apply dist_eq_zero.mp
    have h₀ := (L.dist_tendsto (e a₀) o).mono_left hU
    simp only [L.base] at h₀
    exact tendsto_nhds_unique h₀ (by simpa only [hbase] using hdist a₀)

end CheegerColding.PointedLimit
