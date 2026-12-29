import CheegerColding.HeightMean

/-!
# Full harmonic frames near Euclidean limits

One return map is used for all coordinate and pair directions. The
unit estimates hold simultaneously for this finite family. Each
pair estimate controls one entry of the Gram matrix.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate

variable {m : ℕ} {k : ℕ → ℝ} {δ η : ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, BorelSpace (X i)] {p : ∀ i, X i} {L : PointedLimit (0:V) X p}

theorem PointedLimit.BorelInverse.approximate_frame_close {ξ : ℝ} (A : L.BorelInverse)
    (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i)) (hk : Tendsto k atTop (𝓝 0))
    (e : OrthonormalBasis (Fin (m+1)) ℝ V) (hη : 0 < η) (hξ : 0 < ξ) :
    ∀ᶠ i in atTop, letI := (M i).charts
                   letI := (M i).smooth
                   ∃ u, ApproximateFrame (M i).D (p i) (harmonicLip m) η u ∧
                     ∀ a, ∀ y ∈ ball (p i) 10, |u a y - inner ℝ (A.pull i y) (e a)| ≤ ξ := by
  classical
  obtain ⟨t,ht,hgram,hhess⟩ := choose_direction_tolerance m hη
  let δ := min t ξ
  have hδ := lt_min ht hξ
  have hδ' : δ ≤ t := min_le_left _ _
  have hg : ((m+1:ℕ):ℝ) * (((m+1:ℕ):ℝ) * (polarizationCost m * δ)) ≤ η := by
    apply le_trans _ hgram
    have hp : 0 ≤ polarizationCost m := by unfold polarizationCost; positivity
    gcongr
  have he : ((m+1:ℕ):ℝ) * δ^2 ≤ η := by
    apply le_trans _ hhess
    gcongr
  let d (a b : Fin (m+1)) : ℝ := if a = b then 1 else 0
  have hd (a b) : inner ℝ (e a) (e b) = d a b := e.inner_eq_ite a b
  have hd' (a b) : 0 ≤ d a b := by unfold d; split <;> norm_num
  choose v c hv hc hc' hc₂ hcv using fun a b =>
    unit_sum_direction (e.norm_eq_one a) (e.norm_eq_one b) (hd a b) (hd' a b)
  let _ : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) (X i) := fun i => (M i).charts
  let _ : ∀ i, IsManifold (𝓡 (m+1)) ∞ (X i) := fun i => (M i).smooth
  have hu : ∀ᶠ i in atTop, ∀ a, ∃ u, UnitHeight (M i).D (p i) δ
      (fun y => inner ℝ (A.pull i y) (e a)) u :=
    eventually_all.mpr fun a => A.unit_height hm M hk (e.norm_eq_one a) hδ
  have hw : ∀ᶠ i in atTop, ∀ a b, ∃ u, UnitHeight (M i).D (p i) δ
      (fun y => inner ℝ (A.pull i y) (v a b)) u :=
    eventually_all.mpr fun a => eventually_all.mpr fun b => A.unit_height hm M hk (hv a b) hδ
  filter_upwards [hu,hw,hk.eventually (gt_mem_nhds zero_lt_one)] with i hui hwi hki
  let _ := (M i).connected
  let _ := (M i).proper
  choose u hU using hui
  choose w hW using hwi
  let D := (M i).D
  let g := (M i).g
  let μ := (M i).volume
  let B := ball (p i) 5
  have hs : B ⊆ ball (p i) 10 := ball_subset_ball (by norm_num)
  refine ⟨u,?_,fun a y hy => ((hU a).close y hy).trans (min_le_right _ _)⟩
  refine ⟨fun a => (hU a).smooth,fun a => (hU a).compact,fun a y hy => (hU a).harmonic y
    (hs hy),fun a y hy => (hU a).lip y (hs hy),?_,?_⟩
  · let G := fun b a y => |g.inner y (D.gradient (u a) y) (D.gradient (u b) y) - d a b|
    have hpair (b a) : MeanBound μ B (G b a) (polarizationCost m * δ) := by
      apply (hU a).pair_mean (hU b) (hW a b) hm (M i).complete (M i).intrinsic
        (M i).nonneg hki.le (M i).ricci hδ (hc a b) (hc' a b) (hc₂ a b)
      intro y
      rw [← real_inner_smul_right,hcv,inner_add_right]
    have hh := MeanBound.sum (F := fun b y => ∑ a, G b a y) fun b =>
      MeanBound.sum (F := G b) (hpair b)
    rw [Fintype.card_fin] at hh
    exact (hh.weaken hg).le
  · have hh := MeanBound.sum (F := fun a => hessianSq D (u a)) fun a => (hU a).hessian_mean
    rw [Fintype.card_fin] at hh
    exact (hh.weaken he).le

theorem PointedLimit.BorelInverse.approximate_frame (A : L.BorelInverse)
    (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i)) (hk : Tendsto k atTop (𝓝 0))
    (e : OrthonormalBasis (Fin (m+1)) ℝ V) (hη : 0 < η) :
    ∀ᶠ i in atTop, letI := (M i).charts
                   letI := (M i).smooth
                   ∃ u, ApproximateFrame (M i).D (p i) (harmonicLip m) η u := by
  filter_upwards [A.approximate_frame_close hm M hk e hη zero_lt_one] with i hi
  obtain ⟨u,hu,_⟩ := hi
  exact ⟨u,hu⟩

end CheegerColding
