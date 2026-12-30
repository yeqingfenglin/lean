import KahlerRigidity.UniformEulerScale

/-!
# Projection error on one growth layer

Project the image under the local action back to the real order of the
input. Subtracting the scalar action first leaves the same projection
error, bounded by the tolerance in the moving norm and by a negative
power at every fixed point.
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

variable [ProperSpace X]

/-- Estimates on the kernel of a projection at a real order. -/
structure Gap (A : Subalgebra ℂ (X → ℂ)) (p : X) (α : ℝ)
    (P : Module.End ℂ (X → ℂ)) (C σ T : ℝ) : Prop where
  cost : 0 < C
  gain : 0 < σ
  start : 1 < T
  mem : ∀ f, P f ∈ realGrowth A p α
  fix : ∀ f ∈ realGrowth A p α, P f = f
  bound : ∀ f ∈ A, ∀ R : ℝ, T ≤ R → ∀ r : ℝ, 1 ≤ r → r ≤ R →
    maxModulus p (f - P f) r ≤ C * (r/R)^(α + σ) * maxModulus p f R

variable {P : Module.End ℂ (X → ℂ)} {C σ T : ℝ}

omit [ProperSpace X] in
theorem Gap.error (g : Gap A p α P C σ T) (hf : f ∈ realGrowth A p α)
    (hu : L f ∈ A) {R : ℝ} (hR : T ≤ R) {r : ℝ} (hr : 1 ≤ r) (hrR : r ≤ R) :
    maxModulus p (L f - P (L f)) r ≤
      C * (r/R)^(α + σ) * maxModulus p (L f - (α:ℂ) • f) R := by
  have h := g.bound _ (A.sub_mem hu (A.smul_mem hf.1 (α:ℂ))) R hR r hr hrR
  rw [map_sub,g.fix _ ((realGrowth A p α).smul_mem _ hf),sub_sub_sub_cancel_right] at h
  exact h

theorem Gap.near (g : Gap A p α P C σ T) (hc : ∀ f ∈ A, Continuous f)
    (hf : f ∈ realGrowth A p α) (hu : L f ∈ A) {R : ℝ} (hR : T ≤ R) :
    maxModulus p (P (L f) - (α:ℂ) • f) R ≤
      (1+C) * maxModulus p (L f - (α:ℂ) • f) R := by
  have hr := g.start.le.trans hR
  have hr₀ := zero_lt_one.trans_le hr
  have he := g.error hf hu hR hr le_rfl
  rw [div_self hr₀.ne',one_rpow,mul_one] at he
  have h := modulus_sub_le p (hc _ (A.sub_mem hu (A.smul_mem hf.1 (α:ℂ))))
    (hc _ (A.sub_mem hu (g.mem (L f)).1)) hr₀
  rw [sub_sub_sub_cancel_left] at h
  rw [add_mul,one_mul]
  exact h.trans (add_le_add le_rfl he)

theorem Gap.point (g : Gap A p α P C σ T) (ht : ThreeCircle p A)
    (hc : ∀ f ∈ A, Continuous f) (ha : 0 ≤ α) (hf : f ∈ realGrowth A p α)
    {U : ℝ → Module.End ℂ (X → ℂ)} {η δ : ℝ} (hη : 0 < η) (hδ : δ < σ)
    (h : ∀ᶠ R in atTop, U R f ∈ A ∧
      maxModulus p (U R f - (α:ℂ) • f) R ≤ η * maxModulus p f R) (x : X) :
    Tendsto (fun R => ((R^δ : ℝ) : ℂ) * (P (U R f) x - U R f x)) atTop (𝓝 0) := by
  let r := max 1 (dist p x)
  have hr : 1 ≤ r := le_max_left _ _
  have hr₀ := zero_lt_one.trans_le hr
  have hh : Tendsto
      (fun R : ℝ => (C * r^(α+σ) * η * maxModulus p f 1) * R^(δ-σ)) atTop (𝓝 0) := by
    simpa [neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr hδ)).const_mul
      (C * r^(α+σ) * η * maxModulus p f 1)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hh
  filter_upwards [h,eventually_ge_atTop T,eventually_ge_atTop r] with R hR hT hrR
  have h₀ := hr₀.trans_le hrR
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos h₀ _),
    norm_sub_rev]
  have he := g.error hf hR.1 hT hr hrR
  have hm := (maxModulus_spec p (hc _ (A.sub_mem hR.1 (g.mem (U R f)).1)) hr₀).2 x
    (show dist p x ≤ r from le_max_right _ _)
  have hu := realGrowth_ratio ht hc ha hf zero_lt_one (hr.trans hrR)
  rw [mul_one] at hu
  have hC := g.cost
  refine (mul_le_mul_of_nonneg_left ((hm.trans he).trans (mul_le_mul_of_nonneg_left
    (hR.2.trans (mul_le_mul_of_nonneg_left hu hη.le)) (by positivity)))
    (rpow_pos_of_pos h₀ δ).le).trans_eq ?_
  rw [Real.div_rpow hr₀.le h₀.le,rpow_add h₀,rpow_sub h₀]
  field_simp

end KahlerRigidity.UniformEuler
