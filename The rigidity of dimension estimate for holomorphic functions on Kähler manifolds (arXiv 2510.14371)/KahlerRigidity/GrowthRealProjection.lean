import KahlerRigidity.GrowthRealBound

/-!
# Projection respecting a real growth exponent

There is one projection at each real order. On a ball of radius r
between one and R, its error decays like (r/R) to an exponent strictly
above that order. No growth condition is imposed on the input function.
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
  {A : Subalgebra ℂ (X → ℂ)} {p : X} {f : X → ℂ} {d : ℕ} {α : ℝ}


theorem real_projection_estimate (hg : UniformGradient A)
    (ht : ∀ x, ThreeCircle x A) (hc : ∀ f ∈ A, Continuous f)
    (hl : ∀ {F : ℕ → X → ℂ} {g : X → ℂ}, (∀ i, F i ∈ A) →
      TendstoLocallyUniformlyOn F g atTop univ → g ∈ A) (p : X) (ha : 0 ≤ α) :
    ∃ (P : Module.End ℂ (X → ℂ)) (C δ T : ℝ), 0 < C ∧ 0 < δ ∧ 1 < T ∧
      (∀ f, P f ∈ realGrowth A p α) ∧ (∀ f ∈ realGrowth A p α, P f = f) ∧
      ∀ f ∈ A, ∀ R : ℝ, T ≤ R → ∀ r : ℝ, 1 ≤ r → r ≤ R →
        maxModulus p (f - P f) r ≤ C * (r/R)^(α + δ) * maxModulus p f R := by
  obtain ⟨P,hP,hmem,he⟩ := real_projection hg ht hc p α
  obtain ⟨δ,T,hδ,hT,hs,hgap⟩ := kernel_real_gap hg (ht p) hc hl hP ha he
  have hT₀ := zero_lt_one.trans hT
  let B := 2 * (1+T^α)
  refine ⟨P,T^(α+δ)*B,δ,T,by unfold B; positivity,hδ,hT,hmem,he,?_⟩
  intro f hf R hR r hr hr'
  have hr₀ := zero_lt_one.trans_le hr
  have hR₀ := hT₀.trans_le hR
  have hd := A.sub_mem hf (hmem f).1
  have hz : P (f - P f) = 0 := by rw [map_sub,he _ (hmem f),sub_self]
  have hg' := hgap (R/T) ((one_le_div hT₀).mpr hR) _ hd hz
  rw [div_mul_cancel₀ _ hT₀.ne'] at hg'
  have ho : maxModulus p (f - P f) R ≤ B * maxModulus p f R :=
    residue_outer (ht p) hc ha hf (hmem f) hT hs hR hg'
  have hβ := add_nonneg ha hδ.le
  have hscale : maxModulus p (f - P f) r ≤
      (T * (r/R))^(α+δ) * maxModulus p (f - P f) R := by
    have hn := modulus_nonneg p (hc _ hd) hR₀
    by_cases h : r*T ≤ R
    · exact (outward_ratio (ht p) hd (hc _ hd) hr₀ hT h (hgap r hr _ hd hz)).trans
        (mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity)
          (le_mul_of_one_le_left (by positivity) hT.le) hβ) hn)
    · apply (modulus_mono p (hc _ hd) hr₀ hr').trans
      apply le_mul_of_one_le_left hn (Real.one_le_rpow _ hβ)
      rw [← mul_div_assoc,one_le_div hR₀,mul_comm]
      exact le_of_not_ge h
  refine hscale.trans ((mul_le_mul_of_nonneg_left ho (by positivity)).trans_eq ?_)
  rw [Real.mul_rpow hT₀.le (by positivity)]
  ring

end KahlerRigidity.Liu.GrowthApproximation
