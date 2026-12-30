import Applications.MixedLimitSampling

/-!
# Harmonic frames with almost constant rotated Gram matrices

For each precision the frame works simultaneously for every point
of the half ball. The choice does not depend on any test function.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000

open Set Filter MeasureTheory PoincareMT Metric
open scoped Manifold ContDiff Topology Bundle InnerProductSpace ENNReal
open CheegerColding CheegerColding.GradientEstimate KahlerRigidity.Liu

namespace KahlerRigidity.CheegerColding.MixedLimit

section Frame

variable {m n k : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {x p : X} {u v f h : X → ℝ} {δ : ℝ}

local notation "Iᵣ" => 𝓡 (m+1)


local notation "E" => EuclideanSpace ℝ (Fin k)
local notation "e" => EuclideanSpace.basisFun (Fin k) ℝ

structure Frame (p : X) (pull : X → E) (ε : ℝ) (u : Fin k → X → ℝ)
    (C : Fin k → Fin k → ℝ) : Prop where
  smooth : ∀ a, ContMDiff Iᵣ 𝓘(ℝ, ℝ) ∞ (u a)
  compact : ∀ a, HasCompactSupport (u a)
  harmonic : ∀ a, ∀ y ∈ ball p 10, D.laplacian (u a) y = 0
  lip : ∀ a, ∀ y ∈ ball p 10, g.tangentNorm y (D.gradient (u a) y) ≤ harmonicLip m
  close : ∀ a, ∀ y ∈ ball p 10, |u a y - ⟪pull y, e a⟫_ℝ| ≤ ε
  sample : ∀ x ∈ ball p (1/2), ∃ y ∈ ball x ε, ∀ a b,
    |g.inner y (D.gradient (u a) y) (D.gradient (u b) y) - (if a = b then 1 else 0)| ≤ ε ∧
    |rotation K (u a) (u b) y - C a b| ≤ ε

end Frame

private theorem frame_precision (m k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ η : ℝ, 0 < δ ∧ δ ≤ ε ∧ 0 ≤ η ∧
      (Fintype.card (Fin k × Fin k):ℝ)*rotationCost m δ < η ∧
      (Fintype.card (Fin k × Fin k):ℝ)*((polarizationCost m * δ + η) *
        growthConstant (m+1) 0 6 ε) < ε^2 := by
  let c := (Fintype.card (Fin k × Fin k):ℝ)
  let F (t : ℝ) := c*((polarizationCost m * t + (t + c*rotationCost m t)) *
    growthConstant (m+1) 0 6 ε)
  have hc : Continuous F := by unfold F rotationCost; fun_prop
  have hl : F 0 < ε^2 := by simpa [F,rotationCost_zero] using (sq_pos_of_pos hε)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hf := (hc.tendsto 0).comp ht
  obtain ⟨δ,hδ,hδ',hsmall⟩ :=
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      ((ht.eventually (gt_mem_nhds hε)).and (hf.eventually (gt_mem_nhds hl)))).exists
  have hδ' : δ < ε := hδ'
  exact ⟨δ,δ+c*rotationCost m δ,hδ,hδ'.le,
    add_nonneg hδ.le (mul_nonneg (by unfold c; positivity) (rotationCost_nonneg m δ)),
    lt_add_of_pos_left _ hδ,hsmall⟩

variable {m n k : ℕ} {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
local notation "E" => EuclideanSpace ℝ (Fin k)
local notation "H" => EuclideanSpace ℂ (Fin n)
local notation "e" => EuclideanSpace.basisFun (Fin k) ℝ
variable {L : PointedLimit (0 : EuclideanSpace ℝ (Fin k)) X p} (A : L.BorelInverse)
    (M : ∀ i, RicciModel m 0 (X i))
    (J : ∀ i, letI := (M i).charts
              letI := (M i).smooth
              ParallelComplexStructure (M i).D)

theorem eventual_frame (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∀ᶠ i in atTop, letI := (M i).charts
                   letI := (M i).smooth
                   ∃ (u : Fin k → X i → ℝ) (C : Fin k → Fin k → ℝ), Frame (J i) (p i) (A.pull i) ε u C := by
  classical
  obtain ⟨δ,η,hδ,hδε,hη,hs,hsmall⟩ := frame_precision m k hε
  let d (a b : Fin k) : ℝ := if a = b then 1 else 0
  have hd (a b) : ⟪e a, e b⟫_ℝ = d a b := (e).inner_eq_ite a b
  have hd' (a b) : 0 ≤ d a b := by unfold d; split <;> norm_num
  choose v c hv hc hc' hc₂ hcv using fun a b =>
    unit_sum_direction ((e).norm_eq_one a) ((e).norm_eq_one b) (hd a b) (hd' a b)
  let _ : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) (X i) := fun i => (M i).charts
  let _ : ∀ i, IsManifold (𝓡 (m+1)) ∞ (X i) := fun i => (M i).smooth
  have hu : ∀ᶠ i in atTop, ∀ a, ∃ u, UnitHeight (M i).D (p i) δ
      (fun y => ⟪A.pull i y,e a⟫_ℝ) u :=
    eventually_all.mpr fun a => A.unit_height hm M tendsto_const_nhds ((e).norm_eq_one a) hδ
  have hw : ∀ᶠ i in atTop, ∀ a b, ∃ u, UnitHeight (M i).D (p i) δ
      (fun y => ⟪A.pull i y,v a b⟫_ℝ) u :=
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
      A.unit_height hm M tendsto_const_nhds (hv a b) hδ
  filter_upwards [hu,hw] with i hui hwi
  let _ := (M i).connected
  let _ := (M i).proper
  choose u hU using hui
  choose w hW using hwi
  have hr (y z) : 0 ≤ (M i).D.ricci y z z := by simpa using (M i).ricci y z
  obtain ⟨z,_,hz⟩ := rotation_center (J i) (M i).complete (M i).intrinsic hr
    (f := fun a y => ⟪A.pull i y,e a⟫_ℝ) hU hs
  let C (a b) := rotation (J i) (u a) (u b) z
  refine ⟨u,C,fun a => (hU a).smooth,fun a => (hU a).compact,
    fun a => (hU a).harmonic,fun a => (hU a).lip,
    fun a y hy => ((hU a).close y hy).trans hδε,?_⟩
  apply sample_gram (J i) (M i).complete (M i).intrinsic hr (fun a => (hU a).smooth)
    C (t := polarizationCost m * δ) hη (by unfold polarizationCost; positivity) hε hε' hsmall _ hz
  intro a b
  apply (hU a).pair_mean (hU b) (hW a b) hm (M i).complete (M i).intrinsic
    (M i).nonneg zero_le_one (M i).ricci hδ (hc a b) (hc' a b) (hc₂ a b)
  intro y
  rw [← real_inner_smul_right,hcv,inner_add_right]

theorem choose_eventually {Y : ℕ → Type*} (y : ∀ i, Y i) {P : ∀ i, Y i → Prop}
    (h : ∀ᶠ i in atTop, ∃ a, P i a) :
    ∃ u : ∀ i, Y i, ∀ᶠ i in atTop, P i (u i) := by
  classical
  let u (i) := if h' : ∃ a, P i a then h'.choose else y i
  refine ⟨u,h.mono fun i hi => ?_⟩
  rw [show u i = hi.choose by unfold u; rw [dif_pos hi]]
  exact hi.choose_spec

theorem frame_sequence (hm : 0 < m) :
    ∃ (ε : ℕ → ℝ) (u : ∀ i, Fin k → X i → ℝ) (C : ℕ → Fin k → Fin k → ℝ),
      Tendsto ε atTop (𝓝 0) ∧ (∀ i, 0 < ε i ∧ ε i ≤ 1/2) ∧
      ∀ᶠ i in atTop, letI := (M i).charts
                     letI := (M i).smooth
                     Frame (J i) (p i) (A.pull i) (ε i) (u i) (C i) := by
  let _ : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) (X i) := fun i => (M i).charts
  let _ : ∀ i, IsManifold (𝓡 (m+1)) ∞ (X i) := fun i => (M i).smooth
  let t (j : ℕ) := 1/((j:ℝ)+1)/2
  have ht (j) : 0 < t j ∧ t j ≤ 1/2 := by
    unfold t
    refine ⟨by positivity,?_⟩
    gcongr
    exact (div_le_one (by positivity)).mpr (by simp)
  have ht' : Tendsto t atTop (𝓝 0) := by
    simpa only [zero_div] using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (2 : ℝ)
  let P (i j : ℕ) := ∃ u C, Frame (J i) (p i) (A.pull i) (t j) u C
  obtain ⟨σ,hσ,h⟩ := diagonal_choice P (fun j => eventual_frame A M J hm (ht j).1 (ht j).2)
  obtain ⟨u,hu⟩ := choose_eventually (fun i => (0 : Fin k → X i → ℝ))
    (P := fun i u => ∃ C, Frame (J i) (p i) (A.pull i) (t (σ i)) u C) h
  obtain ⟨C,hC⟩ := choose_eventually (fun _ => (0 : Fin k → Fin k → ℝ)) hu
  exact ⟨t ∘ σ,u,C,ht'.comp hσ,fun i => ht _,hC⟩

end KahlerRigidity.CheegerColding.MixedLimit
