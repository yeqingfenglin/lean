import CheegerColding.TangentRays
import CheegerColding.RenormalizedVolume

/-!
# Extension and radial contraction from a normalized power law

Normalization by the marked unit ball removes the scale factors.
The limiting radial comparison then saturates on every centered ball.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT

variable {m : ℕ} {k w : ℕ → ℝ} {c R r : ℝ}
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
  {Y : Type*} [MetricSpace Y] [ProperSpace Y] {o : Y}

theorem PointedLimit.power_radial_measure [MeasurableSpace Y] [BorelSpace Y]
    (L : PointedLimit o X p)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : Tendsto k atTop (𝓝 0))
    (hw : ∀ i, 0 < w i) (hc : 0 < c)
    (hv : ∀ u : ℝ, 0 < u → Tendsto (fun i => w i * (M i).volume.real (ball (p i) u))
      atTop (𝓝 (c*u^(m+1)))) :
    ∃ μ : Measure Y, μ.Regular ∧ μ.IsOpenPosMeasure ∧ CompactRadialComparison (m+1) 0 μ ∧
      ∀ u : ℝ, 0 < u → μ.real (ball o u) = 1*u^(m+1) := by
  let _ : ∀ i, ProperSpace (X i) := fun i => (M i).proper
  obtain ⟨K,hK⟩ := hk.bddAbove_range
  obtain ⟨φ,μ,hφ,⟨H⟩,hreg,hpos,_,_,hvol⟩ := L.renormalized_volume M
    (K := K) (fun i => hK (mem_range_self i))
  have hrad := H.radial_contraction (hk.comp hφ.tendsto_atTop)
    (n := m+1) (Eventually.of_forall fun i => (M (φ i)).radial_comparison.smul _)
  refine ⟨μ,hreg,hpos,hrad,?_⟩
  intro r hr
  have ht := ((hvol o r hr).2 (fun i => p (φ i)) (by simp [L.base]) _ tendsto_const_nhds).1
  have hu := hv 1 zero_lt_one
  rw [one_pow,mul_one] at hu
  have hl := ((hv r hr).div hu hc.ne').comp hφ.tendsto_atTop
  rw [mul_div_cancel_left₀ _ hc.ne',← one_mul (r^(m+1))] at hl
  exact tendsto_nhds_unique ht (hl.congr' (Eventually.of_forall fun i =>
    mul_div_mul_left _ _ (hw (φ i)).ne'))

theorem PointedLimit.power_ray (L : PointedLimit o X p)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : Tendsto k atTop (𝓝 0))
    (hw : ∀ i, 0 < w i) (hc : 0 < c)
    (hv : ∀ u : ℝ, 0 < u → Tendsto (fun i => w i * (M i).volume.real (ball (p i) u))
      atTop (𝓝 (c*u^(m+1)))) {x : Y} (hx : x ≠ o) :
    ∃ γ : ℝ → Y, γ 0 = o ∧ γ (dist o x) = x ∧
      ∀ s t, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = dist s t := by
  let _ : MeasurableSpace Y := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  obtain ⟨μ,hreg,hp,hrad,hvol⟩ := L.power_radial_measure M hk hw hc hv
  let _ := hreg
  let _ := hp
  exact (L.hasSegments fun i => (M i).hasSegments).ray_through
    (fun _ h => hrad.extend_to hvol hx h)

end CheegerColding