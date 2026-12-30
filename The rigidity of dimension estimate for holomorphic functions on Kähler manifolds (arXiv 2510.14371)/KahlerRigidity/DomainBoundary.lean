import KahlerRigidity.DomainCutoffProfile
import KahlerRigidity.DomainClosed

/-!
# Removing the boundary with a logarithmic weight
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

open UniformSpace PoincareMT.LeviCivitaData.Dirichlet
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {Ω : Set X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)

open Real

theorem cutoff_rate (M C B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a*M ≤ 1 ∧ (C*a)^2 * B ≤ ε := by
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h : Tendsto (fun a => (C*a)^2 * B) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((hid.const_mul C).pow 2).mul_const B
  have ht : Tendsto (fun a : ℝ => a*M) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.mul_const M
  have H : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a*M ≤ 1 ∧ (C*a)^2 * B ≤ ε := by
    filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds zero_lt_one),
      h.eventually (gt_mem_nhds hε)] with a ha h₁ h₂
    exact ⟨ha,h₁.le,h₂.le⟩
  exact H.exists

theorem boundary_log (D : LeviCivitaData g) {η : X → ℝ} (hη : ContMDiff Iᵣ R ∞ η)
    (hΩ : Ω = {x | 0 < η x}) (hc : IsCompact (closure Ω)) :
    BoundaryCutoffs D Ω (fun x => -2 * log (η x)) := by
  intro S hS hs ε hε
  have hp (x) (hx : x ∈ Ω) : 0 < η x := by rwa [hΩ] at hx
  have hlog : ContinuousOn (fun x => log (η x)) S :=
    hη.continuous.continuousOn.log (fun x hx => (hp x (hs hx)).ne')
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn hlog
  have hreg : ContMDiff Iᵣ R ∞
      (fun z => g.inner z (D.gradient η z) (D.gradient η z)) := fun z =>
    (inner_reg g (Eventually.of_forall (D.contMDiff_gradient hη))
      (Eventually.of_forall (D.contMDiff_gradient hη)) (x := z)).self_of_nhds
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hreg.continuous.continuousOn
  obtain ⟨C,hC,hder⟩ := Division.transition_deriv_bound
  obtain ⟨a,ha,haM,haB⟩ := cutoff_rate M C |B| hε
  let χ := logCutoff a ∘ η
  have hsub : tsupport χ ⊆ Ω := by
    have hh : tsupport χ ⊆ {x | exp (-2/a) ≤ η x} := by
      apply closure_minimal _ (isClosed_le continuous_const hη.continuous)
      exact fun x hx => le_of_not_gt fun hn => hx (logCutoff_zero ha hn.le)
    rw [hΩ]
    exact fun x hx => (exp_pos _).trans_le (hh hx)
  have hχ : ContMDiff Iᵣ R ∞ χ := (smooth_logCutoff ha).contMDiff.comp hη
  refine ⟨χ,hχ,hc.of_isClosed_subset (isClosed_tsupport _) (hsub.trans subset_closure),
    hsub,fun x hx => ?_, fun x hx => ?_⟩
  · apply logCutoff_one (hp x (hs hx))
    have hm := hM x hx
    rw [Real.norm_eq_abs] at hm
    linarith only [haM,mul_le_mul_of_nonneg_left (abs_le.mp hm).1 ha.le]
  · have hp' := hp x (hsub hx)
    have he : exp (-(-2 * log (η x))) = η x ^ 2 := by
      rw [show -(-2 * log (η x)) = log (η x) + log (η x) by ring,
        Real.exp_add,Real.exp_log hp',pow_two]
    have hg : D.gradient χ x = deriv (logCutoff a) (η x) • D.gradient η x :=
      D.gradient_comp ((hη x).mdifferentiableAt (by simp))
        ((smooth_logCutoff ha).differentiable (by simp) _)
    simp only [he,hg,map_smul,smul_apply,smul_eq_mul]
    have hb : g.inner x (D.gradient η x) (D.gradient η x) ≤ |B| :=
      (le_abs_self _).trans ((hB x (subset_closure (hsub hx))).trans (le_abs_self _))
    have ht := pow_le_pow_left₀ (abs_nonneg _) (deriv_logCutoff hder ha hp') 2
    rw [sq_abs] at ht
    exact le_trans (le_trans (le_of_eq (by ring)) (mul_le_mul ht hb
      (inner_nonneg g _ _) (sq_nonneg _))) haB

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
