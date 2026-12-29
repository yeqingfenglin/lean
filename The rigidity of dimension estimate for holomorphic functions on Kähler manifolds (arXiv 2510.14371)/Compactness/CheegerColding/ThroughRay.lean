import CheegerColding.BusemannLine

/-!
# Rays from arbitrarily long extensions

The initial segment may be prescribed. Compactness of products of
closed balls is used for the part of the ray after its given point.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] [ProperSpace Y] {p x : Y}

theorem HasSegments.outward_ray (hs : HasSegments Y)
    (h : ∀ D : ℝ, dist x p ≤ D → ∃ b : Y, dist p b = D ∧ dist p x + dist x b = D) :
    ∃ σ : ℝ → Y, σ 0 = x ∧
      (∀ s t, 0 ≤ s → 0 ≤ t → dist (σ s) (σ t) = dist s t) ∧
      ∀ s, 0 ≤ s → dist p (σ s) = dist p x + s := by
  choose b hb he using fun i : ℕ => h (dist p x + i) (by rw [dist_comm]; simp)
  choose γ h₀ h₁ hd using fun i => hs.unit_speed x (b i)
  have hlen (i) : dist x (b i) = i := add_left_cancel (he i)
  let u (i : ℕ) (s : ℝ) := if s ∈ Icc (0:ℝ) i then γ i s else x
  have hdist (i : ℕ) (s) (hs : s ∈ Icc (0:ℝ) i) : dist (u i s) x = s := by
    rw [show u i s = γ i s from if_pos hs,← h₀ i,hd i s (by rwa [hlen])
      0 ⟨le_rfl,dist_nonneg⟩,Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
  have hK := isCompact_univ_pi (fun s : ℝ => isCompact_closedBall x |s|)
  obtain ⟨σ,_,hc⟩ := hK.exists_mapClusterPt (f := atTop) (u := u) (by
    apply le_principal_iff.mpr
    change ∀ᶠ i in atTop, ∀ s ∈ (univ : Set ℝ), u i s ∈ closedBall x |s|
    refine Eventually.of_forall fun i s _ => mem_closedBall.mpr ?_
    by_cases hsi : s ∈ Icc (0:ℝ) i
    · exact (hdist i s hsi).trans_le (le_abs_self s)
    unfold u
    rw [if_neg hsi,dist_self]
    exact abs_nonneg _)
  obtain ⟨U,hU,ht⟩ := mapClusterPt_iff_ultrafilter.mp hc
  have hev := tendsto_pi_nhds.mp ht
  have hmem (s : ℝ) (hs : 0 ≤ s) : ∀ᶠ i : ℕ in (U : Filter ℕ), s ∈ Icc (0:ℝ) (i:ℝ) :=
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop s)).filter_mono hU).mono
      (fun _ hi => ⟨hs,hi⟩)
  refine ⟨σ,?_,?_,?_⟩
  · exact tendsto_nhds_unique (hev 0) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => by simp [u,h₀]))
  · intro s t hs ht
    apply tendsto_nhds_unique ((hev s).dist (hev t))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hmem s hs,hmem t ht] with i hi hj
    rw [show u i s = γ i s from if_pos hi,show u i t = γ i t from if_pos hj]
    exact (hd i s (by rwa [hlen]) t (by rwa [hlen])).symm
  · intro s hs
    apply tendsto_nhds_unique (tendsto_const_nhds.dist (hev s))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hmem s hs] with i hi
    have h₂ := hd i s (by rwa [hlen]) _ ⟨dist_nonneg,le_rfl⟩
    rw [h₁,hlen,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hi.2),
      ← show u i s = γ i s from if_pos hi] at h₂
    linarith only [dist_triangle p x (u i s),dist_triangle p (u i s) (b i),
      hdist i s hi,dist_comm x (u i s),h₂,hb i]

theorem HasSegments.ray_through (hs : HasSegments Y)
    (h : ∀ D : ℝ, dist x p ≤ D → ∃ b : Y, dist p b = D ∧ dist p x + dist x b = D) :
    ∃ γ : ℝ → Y, γ 0 = p ∧ γ (dist p x) = x ∧
      ∀ s t, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = dist s t := by
  obtain ⟨f,h₀,h₁,hf⟩ := hs.unit_speed p x
  obtain ⟨g,hg₀,hg,he⟩ := hs.outward_ray h
  let γ (s : ℝ) := if s ≤ dist p x then f s else g (s - dist p x)
  have hc (s t : ℝ) (hs : 0 ≤ s) (h₁' : s ≤ dist p x) (h₂ : dist p x ≤ t) :
      dist (f s) (g (t-dist p x)) = dist s t := by
    have ht := sub_nonneg.mpr h₂
    have h₃ := hf 0 ⟨le_rfl,dist_nonneg⟩ s ⟨hs,h₁'⟩
    have h₄ := hf s ⟨hs,h₁'⟩ _ ⟨dist_nonneg,le_rfl⟩
    have h₅ := hg 0 _ le_rfl ht
    rw [h₀,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg hs] at h₃
    rw [h₁,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h₁')] at h₄
    rw [hg₀,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg ht] at h₅
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (h₁'.trans h₂))]
    linarith only [dist_triangle p (f s) (g (t-dist p x)),dist_triangle (f s) x (g (t-dist p x)),
      h₃,h₄,h₅,he _ ht]
  refine ⟨γ,by simp [γ,dist_nonneg,h₀],by simp [γ,h₁],?_⟩
  intro s t hs ht
  unfold γ
  split_ifs with h₁' h₂ h₃
  · exact hf _ ⟨hs,h₁'⟩ _ ⟨ht,h₂⟩
  · exact hc _ _ hs h₁' (le_of_not_ge h₂)
  · rw [dist_comm,dist_comm s t]
    exact hc _ _ ht h₃ (le_of_not_ge h₁')
  · rw [hg _ _ (sub_nonneg.mpr (le_of_not_ge h₁')) (sub_nonneg.mpr (le_of_not_ge h₃)),
      Real.dist_eq,Real.dist_eq,sub_sub_sub_cancel_right]

end CheegerColding
