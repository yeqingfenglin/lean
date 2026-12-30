import KahlerRigidity.GrowthExponentUniform

/-!
# Estimating the leading summand

Compare the sum at two radii with a fixed ratio large enough that the
leading degree gains a factor four over all smaller degrees. This
prevents cancellation even if the leading summand varies with radius.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Metric Filter Real
open scoped Topology

namespace KahlerRigidity.Liu.GrowthApproximation
open KahlerRigidity.CheegerColding

variable {X : Type*} [MetricSpace X]
  {A : Subalgebra ℂ (X → ℂ)} {p : X} {f : X → ℂ} {d : ℕ} {α β : ℝ}

theorem separate_scales (hba : β < α) :
    ∃ t : ℝ, 1 < t ∧ 4 * t^β ≤ t^α := by
  obtain ⟨t,ht,h⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    ((tendsto_rpow_atTop (sub_pos.mpr hba)).eventually (eventually_ge_atTop 4))).exists
  have ht' := zero_lt_one.trans ht
  rw [Real.rpow_sub ht'] at h
  exact ⟨t,ht,(le_div_iff₀ (by positivity)).mp h⟩

variable [ProperSpace X] {g : X → ℂ} {R t : ℝ}

theorem modulus_sub_le (p : X) (hf : Continuous f) (hg : Continuous g)
    (hR : 0 < R) :
    maxModulus p (f-g) R ≤ maxModulus p f R + maxModulus p g R := by
  obtain ⟨x,hx,he⟩ := (maxModulus_spec p (f := f-g) (hf.sub hg) hR).1
  rw [he,Pi.sub_apply]
  exact (norm_sub_le _ _).trans (add_le_add ((maxModulus_spec p hf hR).2 x hx)
    ((maxModulus_spec p hg hR).2 x hx))

theorem compare_leading (ht : ThreeCircle p A) (hc : ∀ g ∈ A, Continuous g)
    (hb : 0 ≤ β) (hba : β < α)
    (ht' : 1 < t) (hsep : 4 * t^β ≤ t^α)
    (hR : 0 < R) (hf : f ∈ realGrowth A p α) (hg : g ∈ realGrowth A p β)
    (h : maxModulus p f (t⁻¹*(t*R)) ≤ 2 * (t⁻¹)^α * maxModulus p f (t*R)) :
    maxModulus p f R ≤ 5 * maxModulus p (f+g) R ∧
      maxModulus p g R ≤ 6 * maxModulus p (f+g) R := by
  have ht₀ := zero_lt_one.trans ht'
  have htR := mul_pos ht₀ hR
  have hα := rpow_pos_of_pos ht₀ α
  have hf' := hc _ hf.1
  have hg' := hc _ hg.1
  have hs := (realGrowth A p α).add_mem hf (realGrowth_mono A p hba.le hg)
  have hu := realGrowth_ratio ht hc (hb.trans hba.le) hs hR ht'.le
  have hv := realGrowth_ratio ht hc hb hg hR ht'.le
  have hw := modulus_sub_le p ((hc _ hs.1)) hg' htR
  have hz := modulus_sub_le p ((hc _ hs.1)) hf' hR
  rw [add_sub_cancel_right] at hw
  rw [add_sub_cancel_left] at hz
  rw [inv_mul_cancel_left₀ ht₀.ne',Real.inv_rpow ht₀.le,mul_comm 2,
    mul_assoc,le_inv_mul_iff₀ hα] at h
  have h₁ : maxModulus p f R ≤ 5 * maxModulus p (f+g) R := by
    apply le_of_mul_le_mul_left _ hα
    linarith only [h,hu,hv,hw,mul_le_mul_of_nonneg_right hsep (modulus_nonneg p hg' hR),
      mul_le_mul_of_nonneg_left hz hα.le]
  exact ⟨h₁,by linarith only [hz,h₁]⟩

end KahlerRigidity.Liu.GrowthApproximation
