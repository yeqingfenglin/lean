import KahlerRigidity.Ascoli
import KahlerRigidity.GrowthRatio

/-!
# Compactness at the original scale for functions with bounded outer ratios
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Metric Filter Real
open scoped Topology

namespace KahlerRigidity.Liu.GrowthApproximation
open KahlerRigidity.CheegerColding

variable {X : Type*} [MetricSpace X] [ProperSpace X]
  {A : Subalgebra ℂ (X → ℂ)} {p : X} {f : X → ℂ} {d : ℕ}

theorem compact_normalized (hg : UniformGradient A)
    (hc : ∀ f ∈ A, Continuous f) {F : ℕ → X → ℂ} (hf : ∀ i, F i ∈ A)
    (hn : ∀ i, maxModulus p (F i) 1 = 1)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hb : ∀ R : ℝ, 1 ≤ R → ∀ᶠ i in atTop,
      ∀ x, dist p x ≤ R → ‖F i x‖ ≤ R^((d:ℝ)+δ i)) :
    ∃ (σ : ℕ → ℕ) (g : X → ℂ), StrictMono σ ∧ g ≠ 0 ∧ HasGrowth p d g ∧
      TendstoLocallyUniformlyOn (F ∘ σ) g atTop univ := by
  have ht (R : ℝ) (hR : 1 ≤ R) :
      Tendsto (fun i => R^((d:ℝ)+δ i)) atTop (𝓝 (R^d)) := by
    have he : Continuous fun b : ℝ => R^b :=
      continuous_const.rpow continuous_id (fun _ => .inl (zero_lt_one.trans_le hR).ne')
    simpa only [Function.comp_def,add_zero,Real.rpow_natCast] using
      (he.tendsto _).comp (hδ.const_add (d:ℝ))
  have hloc (R : ℝ) (hR : 1 ≤ R) : ∀ᶠ i in atTop,
      ∀ x, dist p x ≤ R → ‖F i x‖ ≤ R^d + 1 := by
    filter_upwards [hb R hR,(ht R hR).eventually (gt_mem_nhds (lt_add_one _))]
      with i hi hi'
    exact fun x hx => (hi x hx).trans hi'.le
  have h₁ (x : X) (_ : x ∈ univ) : ∃ M : ℝ, ∀ᶠ i in atTop, ‖F i x‖ ≤ M := by
    refine ⟨_,(hloc (dist p x+1) (by simp)).mono (fun i hi => hi x (le_add_of_nonneg_right zero_le_one))⟩
  obtain ⟨C,hC,hg⟩ := hg
  have h₂ (x : X) (_ : x ∈ univ) (ε : ℝ) (hε : 0 < ε) :
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop, ∀ y ∈ univ,
        dist x y < η → dist (F i x) (F i y) < ε := by
    let M := (dist p x + 2)^d + 1
    have hM : 0 < M := by unfold M; positivity
    refine ⟨min 1 (ε/(C*M)),by positivity,?_⟩
    filter_upwards [hloc (dist p x + 2) (by linarith [dist_nonneg (x := p) (y := x)])]
      with i hi
    intro y _ hy
    obtain ⟨hxy,hsmall⟩ := lt_min_iff.mp hy
    have h := hg x (F i) (hf i) 1 M zero_lt_one hM
      (fun z hz => hi z (by linarith only [hz,dist_triangle p x z])) x y
      (by simp) hxy.le
    rw [div_one] at h
    exact h.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp hsmall)
  obtain ⟨σ,hσ,g,hg⟩ := compactness_of_asymptotic_control ⟨p,mem_univ _⟩ F h₁ h₂
  refine ⟨σ,g,hσ,?_,?_,hg⟩
  · intro hz
    subst g
    have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall p 1)).mp (hg.mono (subset_univ _))
    obtain ⟨i,hi⟩ := (Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one).exists
    obtain ⟨x,hx,he⟩ := (maxModulus_spec p (hc _ (hf (σ i))) zero_lt_one).1
    have he' := hi x (mem_closedBall.mpr ((dist_comm x p).trans_le hx))
    simp only [Pi.zero_apply,Function.comp_apply,dist_zero_left,← he,hn] at he'
    exact (lt_irrefl _ he')
  · refine ⟨1,zero_le_one,fun x => ?_⟩
    rw [one_mul]
    have hR : 1 ≤ 1 + dist p x := le_add_of_nonneg_right dist_nonneg
    refine le_of_tendsto_of_tendsto (hg.tendsto_at (mem_univ x)).norm
      ((ht _ hR).comp hσ.tendsto_atTop) ?_
    exact (hσ.tendsto_atTop.eventually (hb _ hR)).mono
      fun i hi => hi x (le_add_of_nonneg_left zero_le_one)

end KahlerRigidity.Liu.GrowthApproximation
