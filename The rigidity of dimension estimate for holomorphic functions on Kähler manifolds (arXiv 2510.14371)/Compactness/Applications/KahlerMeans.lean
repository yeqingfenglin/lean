import KahlerRigidity.CheegerColding.Holomorphic

/-!
# Recovering the source mean defect from scalar stability

On each chosen subsequence of normalized functions, compactness supplies
a further locally uniform limit. The mean value identity for this limit
then identifies the limit of the original averages. This argument also
applies to a zero-dimensional Euclidean limit.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace KahlerRigidity.CheegerColding.BlowDown.Measured

private theorem average_dist_le {S : Type*} [MeasurableSpace S] {ν : Measure S}
    {s : Set S} {u v : S → ℂ} {ε : ℝ}
    (hf : ν s ≠ ⊤) (hu : IntegrableOn u s ν) (hv : IntegrableOn v s ν)
    (he : 0 ≤ ε) (h : ∀ y ∈ s, dist (u y) (v y) ≤ ε) :
    dist (⨍ y in s, u y ∂ν) (⨍ y in s, v y ∂ν) ≤ ε := by
  rw [dist_eq_norm,setAverage_eq,setAverage_eq,← smul_sub,← integral_sub hu hv,
    norm_smul,Real.norm_of_nonneg (by positivity)]
  have ha := norm_setIntegral_le_of_norm_le_const (f := fun y => u y - v y) hf.lt_top
    (fun y hy => by simpa only [dist_eq_norm] using h y hy)
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (ν.real s)⁻¹)).trans ?_
  rw [mul_left_comm]
  by_cases hz : ν.real s = 0
  · simpa [hz] using he
  · simp [hz]

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {j d : ℕ} {A : Subalgebra ℂ (X → ℂ)} {p : X} {μ : Measure X}
    {B : BlowDown X (0 : EuclideanSpace ℝ (Fin j))}

private theorem mean_of_locally_uniform (M : B.Measured μ)
    (hf : ∀ y r, 0 < r → μ (ball y r) ≠ ⊤)
    (hc : UniformGradient A) (h : ∀ x, ThreeCircle x A) (hcont : ∀ g ∈ A, Continuous g)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {f : ℕ → X → ℂ} (hg : ∀ i, f i ∈ growthSpace A p d)
    (hn : ∀ i y, dist (B.center (φ i)) y ≤ B.scale (φ i) → ‖f i y‖ ≤ 1)
    {F : EuclideanSpace ℝ (Fin j) → ℂ} (hF : BallMeanValue F)
    (ha : TendstoLocallyUniformly (fun i z => f i (B.sample (φ i) z)) F atTop)
    (x : EuclideanSpace ℝ (Fin j)) (r : ℝ) (hr : 0 < r) :
    Tendsto (fun i => ⨍ y in B.sourceBall (φ i) x r, (f i y - f i (B.sample (φ i) x)) ∂μ)
      atTop (𝓝 0) := by
  let G (z : EuclideanSpace ℝ (Fin j)) := F z - F x
  have hG : Continuous G := hF.1.sub continuous_const
  have hzero : (⨍ t in ball (0 : EuclideanSpace ℝ (Fin j)) r, G (x-t)) = 0 := by
    rw [setAverage_eq]
    exact (congrArg ((volume.real (ball (0 : EuclideanSpace ℝ (Fin j)) r))⁻¹ • ·)
      (hF.2 x r hr)).trans (smul_zero _)
  have hw := (M.weak x r hr G hG).comp hφ.tendsto_atTop
  rw [hzero] at hw
  refine hw.congr_dist ?_
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht := (tendstoLocallyUniformlyOn_univ.mpr ha).tendsto_at (Set.mem_univ x)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin j)) (2+‖x‖+r+1)).exists_bound_of_continuousOn
    hG.continuousOn
  filter_upwards [M.uniform_on_ball hc h hφ hg hn ha x r hr (ε/4) (by positivity),
    Metric.tendsto_nhds.mp ht (ε/4) (by positivity)] with i hi hi'
  let s := B.sourceBall (φ i) x r
  let u (y : X) := G (M.coord (φ i) y)
  let v (y : X) := f i y - f i (B.sample (φ i) x)
  have hs : μ s ≠ ⊤ := hf _ _ (mul_pos (B.pos _) hr)
  let _ : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hs.lt_top⟩
  have h₁ (y : X) (hy : y ∈ s) : ‖u y‖ ≤ C :=
    hC _ (mem_closedBall_zero_iff.mpr (hi y hy).1)
  have h₂ (y : X) (hy : y ∈ s) : dist (v y) (u y) ≤ ε/2 :=
    (dist_sub_sub_le ..).trans ((add_lt_add (hi y hy).2 hi').le.trans (by linarith))
  have hm : MeasurableSet s := measurableSet_ball
  have hu : IntegrableOn u s μ :=
    Integrable.of_bound (hG.measurable.comp (M.measurable _)).aestronglyMeasurable C
      ((ae_restrict_mem hm).mono h₁)
  have hv : IntegrableOn v s μ := by
    refine Integrable.of_bound ((hcont _ (hg i).1).sub continuous_const).aestronglyMeasurable
      (ε/2+C) ((ae_restrict_mem hm).mono fun y hy => ?_)
    exact (norm_le_norm_sub_add (v y) (u y)).trans
      (add_le_add (by rw [← dist_eq_norm]; exact h₂ y hy) (h₁ y hy))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_comm]
  exact (average_dist_le hs hv hu (by positivity) h₂).trans_lt (half_lt_self he)

/-- The original defect tends to zero along the full sequence. -/
theorem meanDefect_of_stable (M : B.Measured μ)
    (hf : ∀ y r, 0 < r → μ (ball y r) ≠ ⊤)
    (hc : UniformGradient A) (h : ∀ x, ThreeCircle x A) (hcont : ∀ g ∈ A, Continuous g)
    (hs : B.MeanStable A p d) : B.MeanDefect μ A p d := by
  intro φ hφ f hg hn x r hr
  apply tendsto_of_subseq_tendsto
  intro w hw
  obtain ⟨u,_,hu⟩ := strictMono_subseq_of_tendsto_atTop hw
  obtain ⟨v,hv,F,ha,hF,_⟩ := B.compactness hc h (hφ.comp hu) (f := f ∘ (w ∘ u))
    (fun i => hg _) (fun i => hn _)
  let σ := w ∘ (u ∘ v)
  have hσ : StrictMono (φ ∘ σ) := hφ.comp (hu.comp hv)
  have hb := hs _ hσ (f ∘ σ) (fun i => hg _) (fun i => hn _) F hF ha
  exact ⟨u ∘ v,M.mean_of_locally_uniform hf hc h hcont hσ (f := f ∘ σ)
    (fun i => hg _) (fun i => hn _) hb ha x r hr⟩

end KahlerRigidity.CheegerColding.BlowDown.Measured
