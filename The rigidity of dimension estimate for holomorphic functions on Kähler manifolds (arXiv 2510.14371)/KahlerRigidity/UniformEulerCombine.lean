import KahlerRigidity.UniformEulerLayer

/-!
# Combining the projections at different real orders

The projection applied to the output depends on the input layer. This
ensures preservation of the entire real filtration. A finite sum also
transfers pointwise estimates on layers to every function in the truncation.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open PoincareMT Set Metric Filter Real
open scoped Manifold ContDiff Topology

namespace KahlerRigidity.UniformEuler

open CheegerColding Liu Liu.GrowthApproximation UniformDerivation

variable {X : Type*} [MetricSpace X]
  {A : Subalgebra ℂ (X → ℂ)} {p : X} {f : X → ℂ} {d : ℕ} {α β : ℝ}
  {L : Module.End ℂ (X → ℂ)}

variable (S : GrowthSplitting A p d)
  (P : ℝ → Module.End ℂ (X → ℂ))

def combine (U : Module.End ℂ (X → ℂ)) : Module.End ℂ (X → ℂ) :=
  ∑ a ∈ S.degrees, (P a).comp (U.comp (proj S a))

theorem combine_apply (U : Module.End ℂ (X → ℂ)) (ha : α ∈ S.degrees)
    (hf : f ∈ S.space α) : combine S P U f = P α (U f) := by
  unfold combine
  rw [LinearMap.sum_apply,Finset.sum_eq_single_of_mem α ha]
  · simp only [LinearMap.comp_apply,proj_space S ha ha hf,if_true]
  intro b hb hba
  simp only [LinearMap.comp_apply,proj_space S hb ha hf,if_neg hba,map_zero]

theorem combine_mem (hmem : ∀ a ∈ S.degrees, ∀ f, P a f ∈ realGrowth A p a)
    (U : Module.End ℂ (X → ℂ)) : combine S P U ∈ filtered A p d := by
  intro a ha hb
  change realGrowth A p a ≤ (realGrowth A p a).comap (combine S P U)
  conv_lhs => rw [S.filtered a ha hb]
  refine iSup_le fun b => iSup_le fun hb' => iSup_le fun hba => ?_
  intro f hf
  rw [Submodule.mem_comap,combine_apply S P U hb' hf]
  exact realGrowth_mono A p hba (hmem b hb' _)

theorem combine_tendsto {U : ℝ → Module.End ℂ (X → ℂ)} {w : ℝ → ℂ}
    (h : ∀ a ∈ S.degrees, ∀ f ∈ S.space a, ∀ x, Tendsto
      (fun R => w R * (P a (U R f) x - U R f x)) atTop (𝓝 0))
    (hf : f ∈ growthSpace A p d) (x : X) :
    Tendsto (fun R => w R * (combine S P (U R) f x - U R f x)) atTop (𝓝 0) := by
  let v : growthSpace A p d := ⟨f,hf⟩
  have he : ∑ a ∈ S.degrees, S.proj a v = f := S.sum_proj v
  have hh := tendsto_finsetSum S.degrees fun a ha =>
    h a ha _ (S.proj_mem a ha v) x
  simp only [Finset.sum_const_zero] at hh
  apply hh.congr
  intro R
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.sum_apply,←Finset.sum_apply,←map_sum]
  rw [he,combine,LinearMap.sum_apply]
  have hv (a) : proj S a f = S.proj a v := proj_eq S a v
  simp only [LinearMap.comp_apply,hv]

end KahlerRigidity.UniformEuler
