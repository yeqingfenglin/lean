import CheegerColding.ConeError
import CheegerColding.TorsionMoments

/-!
# Choosing the Bochner parameter before taking the limit

First pass to the limit with a fixed positive parameter. The only
surviving upper bound is quadratic in that parameter, whereas the
desired upper bound is linear.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, ProperSpace (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
  {μ : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasureOnCompacts (μ i)] {w : ℕ → ℝ}
  {m : ℕ} {k ε : ℕ → ℝ} {c R r : ℝ}

theorem tendsto_coneMomentBound (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ s : ℝ, 0 < s → Tendsto (fun i => w i * (μ i).real (ball (p i) s))
      atTop (𝓝 (c*s^(m+1)))) (hk : Tendsto k atTop (𝓝 0))
    (he : Tendsto ε atTop (𝓝 0)) (hR : 0 < R) (hr : 0 < r) (δ : ℝ) :
    Tendsto (fun i => w i * coneMomentBound m (k i) R r (ε i) δ (μ i) (p i))
      atTop (𝓝 (bochnerCost fixedProfile.L (m:ℝ)*δ^2 * (c*(r+6)^(m+1)))) := by
  let B := fun t : ℝ => bochnerCost fixedProfile.L ((m:ℝ)*(1+t))
  let K := fun t : ℝ => 2*(m:ℝ)*t^2*torsionEnergyBound m R
  have hB : Continuous B := by unfold B bochnerCost; fun_prop
  have hK : Continuous K := by unfold K; fun_prop
  have ht := tendsto_torsionMomentBound hw hv hk he hR
  have h₀ := ((ht.add (he.mul (hv R hR))).const_mul (torsionCost m R))
  have h₁ := (((hB.tendsto 0).comp hk).const_add (2*δ)).mul h₀
  have h₂ := ((((hB.tendsto 0).comp hk).mul_const (δ^2)).add
    (((hK.tendsto 0).comp hk).pow 2)).mul (hv (r+6) (by positivity))
  convert (h₁.add h₂) using 2
  · dsimp only [coneMomentBound,Function.comp_apply,B,K]
    ring
  · simp [B,K]

theorem eventually_small_moments (hw : ∀ i, 0 < w i)
    (hv : ∀ s : ℝ, 0 < s → Tendsto (fun i => w i * (μ i).real (ball (p i) s))
      atTop (𝓝 (c*s^(m+1)))) (hc : 0 < c) (hk : Tendsto k atTop (𝓝 0))
    (he : Tendsto ε atTop (𝓝 0)) (hR : 0 < R) (hr : 0 < r) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop,
      torsionMomentBound m (k i) R (ε i) (μ i) (p i) ≤ η * (μ i).real (ball (p i) r) ∧
      coneMomentBound m (k i) R r (ε i) δ (μ i) (p i) ≤ 2*δ * (η * (μ i).real (ball (p i) r)) := by
  let B := bochnerCost fixedProfile.L (m:ℝ)
  let V := c*r^(m+1)
  let U := c*(r+6)^(m+1)
  have hv' : 0 < V := by unfold V; positivity
  have hu : 0 < U := by unfold U; positivity
  have hb : 0 < B := bochnerCost_pos fixedProfile.pos.le (by positivity)
  let δ := η*V/(B*U)
  have hd : 0 < δ := by unfold δ; positivity
  have hsmall : 0 < 2*δ*(η*V)-B*δ^2 * U := by
    rw [show B*δ^2 * U = δ*(η*V) by unfold δ; field_simp]
    linarith only [show 0 < δ*(η*V) by positivity]
  have ht := tendsto_torsionMomentBound (fun i => (hw i).le) hv hk he hR
  have hg := tendsto_coneMomentBound (fun i => (hw i).le) hv hk he hR hr δ
  have hvη := (hv r hr).const_mul η
  refine ⟨δ,hd,?_⟩
  filter_upwards [(hvη.sub ht).eventually (lt_mem_nhds
    (by rw [sub_zero]; positivity : 0 < η*(c*r^(m+1))-0)),
    ((hvη.const_mul (2*δ)).sub hg).eventually (lt_mem_nhds hsmall)] with i hi hj
  constructor
  · apply le_of_mul_le_mul_left _ (hw i)
    rw [mul_left_comm (w i) η]
    exact (sub_pos.mp hi).le
  · apply le_of_mul_le_mul_left _ (hw i)
    rw [mul_left_comm (w i) (2*δ),mul_left_comm (w i) η]
    exact (sub_pos.mp hj).le

end CheegerColding