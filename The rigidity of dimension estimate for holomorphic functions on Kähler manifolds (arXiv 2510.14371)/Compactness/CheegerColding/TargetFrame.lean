import CheegerColding.HarmonicFrame

/-!
# Harmonic frames on sequences converging to lower-dimensional Euclidean spaces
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

theorem PointedLimit.BorelInverse.harmonic_frame (A : L.BorelInverse)
    (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i)) (hk : Tendsto k atTop (𝓝 0))
    {j : ℕ} (e : OrthonormalBasis (Fin j) ℝ V) (hη : 0 < η) :
    ∀ᶠ i in atTop, letI := (M i).charts
                   letI := (M i).smooth
                   ∃ u : Fin j → X i → ℝ, HarmonicCoordinates (M i).D (p i) (harmonicLip m) η u := by
  classical
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hh := ((ht.const_mul (polarizationCost m)).const_mul (j:ℝ)).const_mul (j:ℝ)
  have ha := (ht.pow 2).const_mul (j:ℝ)
  simp only [mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hh ha
  obtain ⟨δ,hδ,hg,he⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((hh.eventually (gt_mem_nhds hη)).and (ha.eventually (gt_mem_nhds zero_lt_one)))).exists
  let d (a b : Fin j) : ℝ := if a = b then 1 else 0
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
  refine ⟨u,fun a => (hU a).smooth,fun a => (hU a).compact,fun a y hy => (hU a).harmonic y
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
    have hsm := gramField_smooth D (fun a => (hU a).smooth)
    have hi' : IntegrableOn (fun y => ‖gramField D u y - gramUnit j‖) B μ :=
      integrable_ball_of_continuous (hsm.continuous.sub continuous_const).norm _ _
    exact (hh.weaken hg.le).mono measurableSet_ball hi' (fun y _ => gramField_error _)
  · have hh := MeanBound.sum (F := fun a => hessianSq D (u a)) (fun a => (hU a).hessian_mean)
    rw [Fintype.card_fin] at hh
    exact hh.weaken he.le

end CheegerColding
