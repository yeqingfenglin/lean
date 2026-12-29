import CheegerColding.DyadicDrop

/-!
# Common test endpoints with small Hessian costs

A small dyadic sum at each end controls two integrals on a tiny
common ball. Selecting a point there handles geodesic nonuniqueness
and bad directions for the given pair.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  {n : ℕ} {μ : Measure X} {p x : X} {E : X → ℝ} {s τ δ c : ℝ}

theorem dyadic_match {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1/2) :
    ∃ j : ℕ, 2*r ≤ dyadicRadius 1 j ∧ dyadicRadius 1 j ≤ 4*r := by
  have he : ∃ j : ℕ, dyadicRadius 1 j < 2*r :=
    ((tendsto_nhds_of_tendsto_nhdsWithin (dyadicRadius_tendsto zero_lt_one)).eventually
      (gt_mem_nhds (by positivity : 0 < 2*r))).exists
  classical
  have hm := Nat.find_spec he
  cases hh : Nat.find he with
  | zero =>
    rw [hh] at hm
    simp only [dyadicRadius,pow_zero,mul_one] at hm
    linarith
  | succ j =>
    rw [hh,dyadicRadius_succ] at hm
    exact ⟨j,le_of_not_gt (Nat.find_min he (by omega : j < Nat.find he)),by linarith⟩

theorem scale_cost_integral [ProperSpace X] [BorelSpace X]
    (he : Continuous E) (hs : 0 < s) (hτ : 0 ≤ τ)
    (hp : scaleCost n μ E s p ≤ ENNReal.ofReal τ) {U : Set X} (hU : U ⊆ ball p s) :
    (∫⁻ y in U, ENNReal.ofReal s * timeCost (fun z => ENNReal.ofReal (E z)) p y ∂μ) ≤
      ENNReal.ofReal (τ*s^n) := by
  have hm : Measurable (timeCost (fun z => ENNReal.ofReal (E z)) p) := measurable_timeCost (ENNReal.continuous_ofReal.comp he) p
  rw [lintegral_const_mul _ hm]
  apply (mul_le_mul_right (lintegral_mono_set hU) _).trans
  have hh := mul_le_mul_left hp (ENNReal.ofReal (s^n))
  rw [scaleCost,mul_right_comm,← ENNReal.ofReal_mul (by positivity),
    div_mul_cancel₀ _ (pow_pos hs n).ne',← ENNReal.ofReal_mul hτ] at hh
  exact hh

theorem scale_cost_pair [ProperSpace X] [BorelSpace X] (he : Continuous E)
    (hs : 0 < s) (hτ : 0 ≤ τ) (hδ : 0 < δ) (hc : 0 < c) (hsmall : τ + τ < δ*c)
    (hp : scaleCost n μ E s p ≤ ENNReal.ofReal τ)
    (hx : scaleCost n μ E s x ≤ ENNReal.ofReal τ)
    {U : Set X} (hU : MeasurableSet U) (hpU : U ⊆ ball p s) (hxU : U ⊆ ball x s)
    (hvol : c*s^n ≤ μ.real U)
    {P : X → Prop} (hP : ∀ᵐ y ∂μ.restrict U, P y) :
    ∃ y ∈ U, P y ∧
      s * (timeCost (fun z => ENNReal.ofReal (E z)) p y).toReal ≤ δ ∧
      s * (timeCost (fun z => ENNReal.ofReal (E z)) x y).toReal ≤ δ := by
  let f a y := ENNReal.ofReal s * timeCost (fun z => ENNReal.ofReal (E z)) a y
  have hi : (∫⁻ y in U, f p y + f x y ∂μ) < ENNReal.ofReal δ * μ U := by
    have hm : Measurable (f p) := measurable_const.mul
      (measurable_timeCost (ENNReal.continuous_ofReal.comp he) p)
    rw [lintegral_add_left hm]
    apply lt_of_le_of_lt (add_le_add (scale_cost_integral he hs hτ hp hpU)
      (scale_cost_integral he hs hτ hx hxU))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_mul]
    have hlt := (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < δ*c*s^n)).mpr
      (mul_lt_mul_of_pos_right hsmall (pow_pos hs n))
    rw [mul_assoc,ENNReal.ofReal_mul hδ.le] at hlt
    exact hlt.trans_le (mul_le_mul_right ((ENNReal.ofReal_le_ofReal hvol).trans
      ENNReal.ofReal_toReal_le) _)
  have hex : ∃ y ∈ U, P y ∧ f p y + f x y < ENNReal.ofReal δ := by
    by_contra h
    apply hi.not_ge
    rw [← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hU,hP] with y hy hPy
    exact le_of_not_gt fun hv => h ⟨y,hy,hPy,hv⟩
  obtain ⟨y,hy,hPy,hy'⟩ := hex
  have hle (a : X) (ha : f a y ≤ ENNReal.ofReal δ) :
      s * (timeCost (fun z => ENNReal.ofReal (E z)) a y).toReal ≤ δ := by
    have h := ENNReal.toReal_le_of_le_ofReal hδ.le ha
    unfold f at h
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hs.le] at h
  exact ⟨y,hy,hPy,hle p (le_self_add.trans hy'.le),hle x (le_add_self.trans hy'.le)⟩

end CheegerColding
