import CheegerColding.ThroughRay

/-!
# Complete lines through prescribed pairs

Extend a forward ray backwards from its points at distance tending to
infinity. A compactness argument preserves the prescribed forward ray.
No uniqueness of geodesics is used.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] [ProperSpace Y] {p x : Y}

/-- Each distinct pair extends to a globally minimizing line. -/
def HasCompleteLines (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ p x : Y, x ≠ p → ∃ γ : ℝ → Y, Isometry γ ∧ γ 0 = p ∧ γ (dist p x) = x

theorem HasSegments.opposite_ray (hs : HasSegments Y)
    (he : ∀ p x : Y, x ≠ p → ∀ D : ℝ, dist x p ≤ D →
      ∃ b : Y, dist p b = D ∧ dist p x + dist x b = D)
    {γ : ℝ → Y} (hγ : γ 0 = p)
    (hd : ∀ s t, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = dist s t) :
    ∃ σ : ℝ → Y, σ 0 = p ∧
      (∀ s t, 0 ≤ s → 0 ≤ t → dist (σ s) (σ t) = dist s t) ∧
      ∀ s t, 0 ≤ s → 0 ≤ t → dist (γ s) (σ t) = s+t := by
  have hlen (s : ℝ) (h : 0 ≤ s) : dist (γ s) p = s := by
    rw [← hγ,hd _ _ h le_rfl,Real.dist_eq,sub_zero,abs_of_nonneg h]
  let R (i : ℕ) := (i:ℝ) + 1
  have hR (i : ℕ) : 0 < R i := by unfold R; positivity
  have hne (i : ℕ) : p ≠ γ (R i) :=
    (dist_pos.mp ((hR i).trans_eq (hlen _ (hR i).le).symm)).symm
  choose f h₀ hf hf' using fun i => hs.outward_ray (he (γ (R i)) p (hne i))
  let u (i : ℕ) (t : ℝ) := f i |t|
  have hu (i : ℕ) (t : ℝ) : dist (u i t) p = |t| := by
    rw [← h₀ i]
    unfold u
    rw [hf _ _ _ (abs_nonneg t) le_rfl,Real.dist_eq,sub_zero,abs_abs]
  have hK := isCompact_univ_pi (fun t : ℝ => isCompact_closedBall p |t|)
  obtain ⟨σ,_,hc⟩ := hK.exists_mapClusterPt (f := atTop) (u := u) (by
    apply le_principal_iff.mpr
    change ∀ᶠ i in atTop, ∀ t ∈ (univ : Set ℝ), u i t ∈ closedBall p |t|
    exact Eventually.of_forall fun i t _ => mem_closedBall.mpr (hu i t).le)
  obtain ⟨U,hU,ht⟩ := mapClusterPt_iff_ultrafilter.mp hc
  have hev := tendsto_pi_nhds.mp ht
  refine ⟨σ,?_,?_,?_⟩
  · exact tendsto_nhds_unique (hev 0) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => by simp [u,h₀]))
  · intro s t hs ht
    apply tendsto_nhds_unique ((hev s).dist (hev t))
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)
    change dist s t = dist (u i s) (u i t)
    unfold u
    rw [abs_of_nonneg hs,abs_of_nonneg ht,hf i s t hs ht]
  · intro s t hs ht
    apply tendsto_nhds_unique (tendsto_const_nhds.dist (hev t))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop s)).filter_mono hU] with i hi
    have hsi : s ≤ R i := hi.trans (lt_add_one _).le
    have ha := hd (R i) s (hR i).le hs
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hsi)] at ha
    have hb := hf' i t ht
    rw [hlen _ (hR i).le] at hb
    have hu' := hu i t
    rw [abs_of_nonneg ht] at hu'
    rw [show f i t = u i t by simp [u,abs_of_nonneg ht]] at hb
    linarith only [hlen _ hs,ha,hb,hu',dist_triangle (γ (R i)) (γ s) (u i t),
      dist_triangle_right (γ s) (u i t) p]

theorem HasSegments.complete_lines (hs : HasSegments Y)
    (he : ∀ p x : Y, x ≠ p → ∀ D : ℝ, dist x p ≤ D →
      ∃ b : Y, dist p b = D ∧ dist p x + dist x b = D) :
    HasCompleteLines Y := by
  intro p x hx
  obtain ⟨u,hu,hux,du⟩ := hs.ray_through (he p x hx)
  obtain ⟨v,_,dv,dc⟩ := hs.opposite_ray he hu du
  let γ (s : ℝ) := if 0 ≤ s then u s else v (-s)
  have hpos (s : ℝ) (h : 0 ≤ s) : γ s = u s := if_pos h
  have hneg (s : ℝ) (h : s < 0) : γ s = v (-s) := if_neg (not_le.mpr h)
  have hcross (s t : ℝ) (hs : 0 ≤ s) (ht : t < 0) : dist (γ s) (γ t) = dist s t := by
    rw [hpos s hs,hneg t ht,dc _ _ hs (neg_nonneg.mpr ht.le),Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (ht.le.trans hs)),sub_eq_add_neg]
  refine ⟨γ,?_,(hpos 0 le_rfl).trans hu,(hpos _ dist_nonneg).trans hux⟩
  apply Isometry.of_dist_eq
  intro s t
  rcases le_or_gt 0 s with hs | hs <;> rcases le_or_gt 0 t with ht | ht
  · rw [hpos s hs,hpos t ht,du s t hs ht]
  · exact hcross s t hs ht
  · rw [dist_comm (γ s),dist_comm s,hcross t s ht hs]
  · rw [hneg s hs,hneg t ht,dv _ _ (neg_nonneg.mpr hs.le) (neg_nonneg.mpr ht.le),
      Real.dist_eq,Real.dist_eq,neg_sub_neg,abs_sub_comm]

end CheegerColding
