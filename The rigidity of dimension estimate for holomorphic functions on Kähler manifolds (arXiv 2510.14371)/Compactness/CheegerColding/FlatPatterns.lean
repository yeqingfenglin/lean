import CheegerColding.ConeSpine
import CheegerColding.TangentSplitting
import CheegerColding.TangentExistence
import CheegerColding.WeightedSamples

/-!
# Quantitative detection of the singular strata

Approximate copies of growing Euclidean balls at arbitrarily small
scales yield a complete Euclidean flat in a tangent. Conversely, a
flat in any moving blow-up furnishes approximate copies on all the
corresponding scales, with the same center.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] {x : Y} {j k : ℕ} {ε R : ℝ}

def FlatApprox (k : ℕ) (x : Y) (R ε : ℝ) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin k) → Y, f 0 = x ∧
    ∀ u ∈ closedBall 0 R, ∀ v ∈ closedBall 0 R, |dist (f u) (f v) - dist u v| ≤ ε

def flatBad (k j : ℕ) (Y : Type*) [MetricSpace Y] : Set Y :=
  {z | ∀ r : Ioi (0:ℝ), r.val ≤ 1/((j:ℝ)+1) →
    ¬FlatApprox k (⟨z⟩ : Rescaling Y r) ((j:ℝ)+1) (1/((j:ℝ)+1))}

/-- No proper tangent splits off more than k Euclidean directions.
Compactness produces tangent spaces in the lowest universe. -/
def stratum (k : ℕ) (Y : Type*) [MetricSpace Y] : Set Y :=
  {z | ∀ (T : Type) [MetricSpace T] [ProperSpace T] (v : T),
    TangentAt z v → ¬SplitsEuclidean (k+1) T}

variable {T : Type*} [MetricSpace T] {v : T} {z : ℕ → Y}

theorem MovingBlowup.no_flat (A : MovingBlowup z v)
    (h : ∀ i, z i ∈ flatBad k j Y) : ¬HasFlat k v := by
  rintro ⟨f,hf,h₀⟩
  let R := (j:ℝ)+1
  have hr : 0 < R := by unfold R; positivity
  have he : 0 < 1/R := one_div_pos.mpr hr
  obtain ⟨i,hi,hi'⟩ := ((A.vanishes.eventually (gt_mem_nhds he)).and
    (A.limit.distortion R hr (1/R) he)).exists
  refine h i _ hi.le ⟨A.limit.sample i ∘ f,by simp [h₀,A.limit.base],?_⟩
  have hb (u) (hu : u ∈ closedBall 0 R) : f u ∈ closedBall v R :=
    mem_closedBall.mpr (by rw [← h₀,hf.dist_eq]; exact mem_closedBall.mp hu)
  intro u hu w hw
  simpa only [hf.dist_eq,Function.comp_apply] using hi' _ (hb u hu) _ (hb w hw)

theorem TangentAt.hasFlat [ProperSpace T] (A : TangentAt x v)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (h : ∀ i, FlatApprox k (⟨x⟩ : Rescaling Y (A.scale i)) ((φ i:ℝ)+1) (1/((φ i:ℝ)+1))) :
    HasFlat k v := by
  choose f h₀ hf using h
  refine A.limit.isometry_of_configurations 0 f h₀ ?_
  intro a b
  have ht := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hφ.tendsto_atTop
  have hb (u : EuclideanSpace ℝ (Fin k)) :
      ∀ᶠ i in atTop, u ∈ closedBall 0 ((φ i:ℝ)+1) := by
    filter_upwards [ht.eventually (eventually_ge_atTop (dist u 0))] with i hi
    exact mem_closedBall.mpr (hi.trans (le_add_of_nonneg_right zero_le_one))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hb a,hb b,(tendsto_one_div_add_atTop_nhds_zero_nat.comp
    hφ.tendsto_atTop).eventually (gt_mem_nhds hε)] with i ha hb hi
  exact (Real.dist_eq _ _).trans_lt ((hf i a ha b hb).trans_lt hi)

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {p : ∀ i, X i}
  {m : ℕ} {κ : ℕ → ℝ} {K : ℝ} {o : Y}

theorem PointedLimit.stratum_cover (L : PointedLimit o X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (κ i) (X i)) (hk : ∀ i, κ i ≤ K) (k : ℕ) :
    stratum k Y ⊆ ⋃ j, flatBad (k+1) j Y := by
  intro x hx
  by_contra h
  have hbad (j : ℕ) : ∃ r : Ioi (0:ℝ), r.val ≤ 1/((j:ℝ)+1) ∧
      FlatApprox (k+1) (⟨x⟩ : Rescaling Y r) ((j:ℝ)+1) (1/((j:ℝ)+1)) := by
    by_contra! hn
    exact h (mem_iUnion.mpr ⟨j,hn⟩)
  choose r hr hf using hbad
  have h₁ (i : ℕ) : (r i).val ≤ 1 :=
    (hr i).trans ((div_le_one (by positivity)).mpr (by simp))
  have ht := squeeze_zero (fun i => (r i).property.le) hr tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ,T,d,v,hφ,hT,A,he⟩ := L.tangent_subsequence M hk x r h₁ ht
  let _ := hT
  have hs : SplitsLines T := by
    intro γ hγ
    obtain ⟨e,he,_⟩ := A.splitting L hm M hk hγ
    exact ⟨e,he⟩
  apply hx T v A
  apply (hs.splitsEuclidean_iff v).mpr
  apply A.hasFlat hφ
  rw [he]
  exact fun i => hf (φ i)

end CheegerColding