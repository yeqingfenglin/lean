import KahlerRigidity.UniformEulerApprox
import KahlerRigidity.UniformEulerRepair

/-!
# Positive product rules on every truncation

Choose the tolerance from the uniform projection bounds. The layerwise
projection spends half of it. The correction restoring all product rules
costs less than the other half on every sufficiently large ball.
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

variable [ProperSpace X] {S : GrowthSplitting A p d}

theorem positive_truncation (hg : UniformGradient A) (ht : ∀ x, ThreeCircle x A)
    (hc : ∀ f ∈ A, Continuous f)
    (hl : ∀ {F : ℕ → X → ℂ} {g : X → ℂ}, (∀ i, F i ∈ A) →
      TendstoLocallyUniformlyOn F g atTop univ → g ∈ A)
    (hap : Approximate S) :
    ∃ L, Good A p d L ∧ Positive A p d L := by
  let _ := finite_growth hg ht hc p d
  obtain ⟨ε,hε,hpos⟩ := positive_of_near S (ht p) hc
  have he := half_pos hε
  obtain ⟨T,U,δ,hδ,hu,hT,hh⟩ := approximate_filtered hg ht hc hl hap he
  obtain ⟨B,hB,hb⟩ := repair (defect_tendsto hu hh)
  have hs := small_outer hg ht hc hδ hb S he
  obtain ⟨R,hR,hr,ht',hb'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hpos.and (hT.and hs))).exists
  refine ⟨_,hB R,hr _ (hB R).1 ?_⟩
  intro a ha ha₀ f hf
  have hf' := S.le _ ha hf
  have hu' := (maps (T R).property f hf').1
  have hv' := (maps (B R).property f hf').1
  have hu₀ := hc _ (A.sub_mem hu' (A.smul_mem hf'.1 (a:ℂ)))
  rw [LinearMap.sub_apply,sub_right_comm]
  apply (modulus_sub_le p hu₀ (hc _ hv') hR).trans
  apply (add_le_add (ht' a ha f hf) (hb' a ha ha₀ f hf)).trans_eq
  ring

end KahlerRigidity.UniformEuler
