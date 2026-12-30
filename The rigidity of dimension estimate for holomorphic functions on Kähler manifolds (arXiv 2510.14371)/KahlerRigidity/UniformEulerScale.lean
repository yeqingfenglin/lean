import KahlerRigidity.UniformEulerUnit
import KahlerRigidity.GrowthRealProjection

/-!
# Small corrections at the moving radius

On a fixed positive layer, a single outer ratio and the three-circle
inequality give a uniform lower power bound. This absorbs an arbitrarily
small fixed power loss in comparison with the exact upper estimate.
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

theorem lower_power (hg : UniformGradient A) (ht : ∀ x, ThreeCircle x A)
    (hc : ∀ f ∈ A, Continuous f) (ha : α ∈ S.degrees) (ha₀ : 0 < α)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ f ∈ S.space α,
      R^α * maxModulus p f 1 ≤ R^δ * maxModulus p f R := by
  let _ := finite_growth hg ht hc p d
  let _ := Submodule.finiteDimensional_of_le (S.le α ha)
  let b := max 0 (α - δ/2)
  have hb : 0 ≤ b := le_max_left _ _
  have hbα : b < α := max_lt ha₀ (by linarith)
  have hgap : 0 < δ - (α - b) := by linarith [show α - δ/2 ≤ b from le_max_right _ _]
  obtain ⟨s,hs,hr⟩ := ((eventually_ge_atTop (1:ℝ)).and (uniform_lower_ratio
    hg (ht p) hc (S.le α ha) (S.degree α ha) (S.bounded α ha) hb hbα
    (show (1:ℝ) < 2 by norm_num))).exists
  have hs₀ := zero_lt_one.trans_le hs
  filter_upwards [eventually_ge_atTop (s*2),(tendsto_rpow_atTop hgap).eventually
    (eventually_ge_atTop (s^b))] with R hR hv
  have hR₀ := (mul_pos hs₀ (by norm_num : (0:ℝ)<2)).trans_le hR
  intro f hf
  have hf' := (S.le _ ha hf).1
  have hh := (modulus_mono p (hc _ hf') zero_lt_one hs).trans
    (outward_ratio (ht p) hf' (hc _ hf') hs₀ (by norm_num) hR (hr f hf))
  refine (mul_le_mul_of_nonneg_left hh (rpow_pos_of_pos hR₀ _).le).trans ?_
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (modulus_nonneg p (hc _ hf') hR₀)
  rw [Real.div_rpow hs₀.le hR₀.le,←mul_div_assoc,div_le_iff₀ (rpow_pos_of_pos hR₀ _)]
  change s^b ≤ R^(δ - (α - b)) at hv
  apply (mul_le_mul_of_nonneg_left hv (rpow_pos_of_pos hR₀ α).le).trans_eq
  rw [←rpow_add hR₀,←rpow_add hR₀]
  congr 1
  ring

/-- The weighted pointwise rate implies a uniform estimate on every
positive layer, now using the norm on the moving ball. -/
theorem small_outer (hg : UniformGradient A) (ht : ∀ x, ThreeCircle x A)
    (hc : ∀ f ∈ A, Continuous f) {B : ℝ → filtered A p d}
    {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ f : X → ℂ, ∀ x,
      Tendsto (fun R => ((R^δ : ℝ) : ℂ) * (B R).val f x) atTop (𝓝 0))
    (S : GrowthSplitting A p d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ α ∈ S.degrees, 0 < α → ∀ f ∈ S.space α,
      maxModulus p ((B R).val f) R ≤ ε * maxModulus p f R := by
  have hu := small_unit hg ht hc h hε
  have hl : ∀ᶠ R : ℝ in atTop, ∀ α ∈ S.degrees, 0 < α → ∀ f ∈ S.space α,
      R^α * maxModulus p f 1 ≤ R^δ * maxModulus p f R := by
    apply (eventually_all_finset S.degrees).mpr
    intro a ha
    by_cases ha₀ : 0 < a
    · exact (lower_power hg ht hc ha ha₀ hδ).mono fun R hr _ => hr
    exact Eventually.of_forall fun _ h => (ha₀ h).elim
  filter_upwards [eventually_ge_atTop (1:ℝ),hu,hl] with R hR hv hr
  intro α ha ha₀ f hf
  have hR₀ := zero_lt_one.trans_le hR
  have hm : (B R).val f ∈ realGrowth A p α :=
    (B R).property α ha₀.le (S.bounded _ ha) f (S.space_le_realGrowth ha hf)
  have hb := realGrowth_ratio (ht p) hc ha₀.le hm zero_lt_one hR
  rw [mul_one] at hb
  apply hb.trans
  have he := hv f (S.le _ ha hf)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hR₀ _)] at he
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hR₀ δ)
  calc
    _ = R^α * (R^δ * maxModulus p ((B R).val f) 1) := by ring
    _ ≤ R^α * (ε * maxModulus p f 1) :=
      mul_le_mul_of_nonneg_left he (rpow_pos_of_pos hR₀ _).le
    _ = ε * (R^α * maxModulus p f 1) := by ring
    _ ≤ ε * (R^δ * maxModulus p f R) := mul_le_mul_of_nonneg_left (hr α ha ha₀ f hf) hε.le
    _ = _ := by ring

end KahlerRigidity.UniformEuler
