import KahlerRigidity.CheegerColding.Diagonal
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Geodesic segments in proper factors of blow-downs

A segment joining two sample points lifts to the model up to the
distortion error. Projecting by a nonexpanding map retains the upper
distance estimate. If the endpoint distance is preserved, that estimate
is sharp throughout the limiting segment.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open Filter Metric Set
open scoped Topology

/-- Constant-speed minimizing segments, parametrized on the closed unit interval. -/
def HasSegments (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧ ∀ s ∈ Icc (0 : ℝ) 1,
    ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) = dist s t * dist x y

variable {X Z Y : Type*} [MetricSpace X] [MetricSpace Z] [MetricSpace Y] {z : Z}

/-- Approximate lifts can be chosen with both endpoints fixed. -/
private theorem BlowDown.approximate_segment (D : BlowDown X z) (h : HasSegments X)
    (w : Z) {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ 1) :
    ∃ u : ℝ → Z, u 0 = z ∧ u 1 = w ∧ (∀ t, dist (u t) z ≤ dist z w + 2) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (u s) (u t) ≤ dist s t * dist z w + 4*ε := by
  obtain ⟨i,hi⟩ := (D.approx (dist z w + 2) (by positivity) ε hε).exists
  let f := D.sample i
  let r := D.scale i
  have hr : 0 < r := D.pos i
  have hdist : dist (f z) (f w) / r ≤ dist z w + ε := by
    have he := (abs_le.mp (hi.distortion z w (by simp; positivity)
      (by rw [dist_comm]; linarith))).2
    exact sub_le_iff_le_add'.mp he
  obtain ⟨γ,h₀,h₁,hγ⟩ := h (f z) (f w)
  have hbound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (γ s) (γ t) / r ≤ dist s t * dist z w + ε := by
    rw [hγ s hs t ht,mul_div_assoc]
    have hst : dist s t ≤ 1 := by
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [hs.1,hs.2,ht.1,ht.2]
    exact (mul_le_mul_of_nonneg_left hdist dist_nonneg).trans (by
      rw [mul_add]; exact add_le_add_right (mul_le_of_le_one_left hε.le hst) _)
  have hex (t : ℝ) : ∃ a : Z, (t = 0 → a = z) ∧ (t = 1 → a = w) ∧
      dist a z ≤ dist z w + 2 ∧ (t ∈ Icc (0 : ℝ) 1 → dist (γ t) (f a) / r ≤ ε) := by
    by_cases ht₀ : t = 0
    · subst t
      exact ⟨z,fun _ => rfl,by simp,by simp; positivity,by simp [h₀,hε.le]⟩
    by_cases ht₁ : t = 1
    · subst t
      exact ⟨w,by simp,fun _ => rfl,by rw [dist_comm]; linarith,by simp [h₁,hε.le]⟩
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · have h₀' := hbound t ht 0 (left_mem_Icc.mpr zero_le_one)
      rw [h₀,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at h₀'
      have hle := mul_le_of_le_one_left (dist_nonneg (x := z) (y := w)) ht.2
      have hu : dist (γ t) (f z) / r ≤ dist z w + ε := by linarith
      obtain ⟨a,ha,hb⟩ := hi.dense (γ t) (hu.trans (by linarith))
      exact ⟨a,fun h => (ht₀ h).elim,fun h => (ht₁ h).elim,ha.trans (by
        change dist (γ t) (f z) / r + ε ≤ _
        linarith),fun _ => hb⟩
    exact ⟨z,fun _ => rfl,fun h => (ht₁ h).elim,by simp; positivity,fun h => (ht h).elim⟩
  choose u hu₀ hu₁ hu he using hex
  refine ⟨u,hu₀ 0 rfl,hu₁ 1 rfl,hu,fun s hs t ht => ?_⟩
  have hl := div_le_div_of_nonneg_right
    (dist_triangle4_left (γ s) (γ t) (f (u s)) (f (u t))) hr.le
  rw [add_div,add_div] at hl
  have hm : -ε ≤ dist (f (u s)) (f (u t)) / r - dist (u s) (u t) :=
    (abs_le.mp (hi.distortion _ _ (hu _) (hu _))).1
  linarith only [hm,hl,hbound s hs t ht,he s hs,he t ht]

private theorem segment_isometric_of_le (u : ℝ → Y) {L : ℝ}
    (he : dist (u 0) (u 1) = L)
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (u s) (u t) ≤ dist s t * L) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (u s) (u t) = dist s t * L := by
  have hle (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
      dist (u s) (u t) = dist s t * L := by
    refine le_antisymm (hu s hs t ht) ?_
    have h₁ := hu 0 (left_mem_Icc.mpr zero_le_one) s hs
    have h₂ := hu t ht 1 (right_mem_Icc.mpr zero_le_one)
    rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg hs.1] at h₁
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2)] at h₂
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hst)]
    linarith only [h₁,h₂,he,dist_triangle4 (u 0) (u s) (u t) (u 1)]
  intro s hs t ht
  rcases le_total s t with h | h
  · exact hle s hs t ht h
  rw [dist_comm,dist_comm s]
  exact hle t ht s hs h

/-- If projection onto a proper metric space preserves the endpoint
distance, a limiting segment exists in the projected space. -/
theorem BlowDown.projected_segment [ProperSpace Y] (D : BlowDown X z) (h : HasSegments X)
    (P : Z → Y) (hP : ∀ a b, dist (P a) (P b) ≤ dist a b)
    (w : Z) (he : dist (P z) (P w) = dist z w) :
    ∃ γ : ℝ → Y, γ 0 = P z ∧ γ 1 = P w ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (γ s) (γ t) = dist s t * dist z w := by
  let ε := fun i : ℕ => 1 / ((i : ℝ) + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he₁ (i : ℕ) : ε i ≤ 1 :=
    (div_le_iff₀ (by positivity : 0 < (i : ℝ)+1)).mpr (by simp)
  choose u hu₀ hu₁ hu hb using fun i => D.approximate_segment h w
    (show 0 < ε i by unfold ε; positivity) (he₁ i)
  let v := fun i => P ∘ u i
  have hK := isCompact_univ_pi (fun _ : ℝ => isCompact_closedBall (P z) (dist z w + 2))
  obtain ⟨γ,_,hγ⟩ := hK.exists_mapClusterPt (f := atTop) (u := v) (by
    apply le_principal_iff.mpr
    change ∀ᶠ i : ℕ in atTop, ∀ t ∈ (Set.univ : Set ℝ), v i t ∈ closedBall (P z) (dist z w + 2)
    apply Eventually.of_forall
    intro i t _
    exact mem_closedBall.mpr ((hP _ _).trans (hu i t)))
  have h₀ : γ 0 = P z := by
    have hc : IsClosed {f : ℝ → Y | f 0 = P z} := isClosed_eq (continuous_apply _) continuous_const
    exact hc.mem_of_mapClusterPt hγ (Eventually.of_forall fun i => congrArg P (hu₀ i))
  have h₁ : γ 1 = P w := by
    have hc : IsClosed {f : ℝ → Y | f 1 = P w} := isClosed_eq (continuous_apply _) continuous_const
    exact hc.mem_of_mapClusterPt hγ (Eventually.of_forall fun i => congrArg P (hu₁ i))
  refine ⟨γ,h₀,h₁,segment_isometric_of_le γ (by rw [h₀,h₁,he]) ?_⟩
  intro s hs t ht
  obtain ⟨U,hU,htend⟩ := mapClusterPt_iff_ultrafilter.mp hγ
  have hv := tendsto_pi_nhds.mp htend
  have hlim : Tendsto (fun i => dist s t * dist z w + 4*ε i) (U : Filter ℕ)
      (𝓝 (dist s t * dist z w)) := by
    simpa only [mul_zero,add_zero] using
      ((hε.mono_left hU).const_mul 4).const_add (dist s t * dist z w)
  exact le_of_tendsto_of_tendsto ((hv s).dist (hv t)) hlim
    (Eventually.of_forall fun i => (hP _ _).trans (hb i s hs t ht))

/-- A nontrivial proper residual factor contains a positive-length segment
centered at an interior point. -/
theorem BlowDown.factor_segment {k : ℕ} {y : Y} [ProperSpace Y] [Nontrivial Y]
    (D : BlowDown X (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)),y))) (h : HasSegments X) :
    ∃ γ : ℝ → Y, ∃ a : ℝ, 0 < a ∧ ∀ s ∈ Icc (-a) a, ∀ t ∈ Icc (-a) a,
      dist (γ s) (γ t) = dist s t := by
  obtain ⟨w,hw⟩ := exists_ne y
  let j := fun b : Y => WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), b)
  have he : dist (j y) (j w) = dist y w := by
    rw [WithLp.prod_dist_eq_add (by norm_num)]
    change (dist (0 : EuclideanSpace ℝ (Fin k)) 0 ^ (2 : ENNReal).toReal +
        dist y w ^ (2 : ENNReal).toReal) ^ (1 / (2 : ENNReal).toReal) = _
    rw [dist_self, Real.zero_rpow (by norm_num), zero_add, ← Real.rpow_mul dist_nonneg,
      mul_one_div_cancel (by norm_num), Real.rpow_one]
  obtain ⟨γ,_,_,hγ⟩ := D.projected_segment h WithLp.snd WithLp.dist_snd_le (j w) he.symm
  let L := dist (j y) (j w)
  have hL : 0 < L := by unfold L; rw [he]; exact dist_pos.mpr hw.symm
  let τ := fun s : ℝ => s / L + 1/2
  have hm (s : ℝ) (hs : s ∈ Icc (-(L/2)) (L/2)) : τ s ∈ Icc (0 : ℝ) 1 := by
    have hl : -(1/2 : ℝ) ≤ s/L := (le_div_iff₀ hL).mpr (by linarith [hs.1])
    have hu : s/L ≤ 1/2 := (div_le_iff₀ hL).mpr (by linarith [hs.2])
    unfold τ
    exact ⟨by linarith,by linarith⟩
  refine ⟨γ ∘ τ,L/2,half_pos hL,fun s hs t ht => ?_⟩
  change dist (γ (τ s)) (γ (τ t)) = dist s t
  rw [hγ _ (hm s hs) _ (hm t ht)]
  change dist (τ s) (τ t) * L = dist s t
  unfold τ
  rw [Real.dist_eq,Real.dist_eq,add_sub_add_right_eq_sub,← sub_div,abs_div,abs_of_pos hL,
    div_mul_cancel₀ _ hL.ne']

end KahlerRigidity.CheegerColding
