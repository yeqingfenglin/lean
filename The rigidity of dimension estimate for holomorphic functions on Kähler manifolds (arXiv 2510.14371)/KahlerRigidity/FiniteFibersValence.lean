import KahlerRigidity.FiniteFibersArea
import KahlerRigidity.FiniteCoordinates

/-!
# From Jacobian bounds to finite actual fibers

Finiteness of one weighted Jacobian integral with positive weight
suffices for almost-everywhere finiteness. Local density bounds on the
Jacobian measure give a sharp uniform bound on the number of regular
preimages of every value. No separation by additional functions is used.
-/

noncomputable section
set_option autoImplicit false

open PoincareMT Filter Set MeasureTheory TopologicalSpace
open scoped Manifold Bundle Topology ENNReal

namespace KahlerRigidity.CheegerColding.HolomorphicImage

variable {n k : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ,E)
variable {F : X → Fin n → ℂ}

omit [IsManifold Iₙ 1 X] in
theorem multiplicity_ge {z : E} {a : Fin k → X}
    (hz : ∀ i, F (a i) = z) (hr : ∀ i, a i ∈ regular F) (hi : Function.Injective a) :
    (k : ℝ≥0∞) ≤ multiplicity F z := by
  have ha : MapsTo a univ (regular F ∩ F ⁻¹' {z}) := fun i _ => ⟨hr i,hz i⟩
  have h := ENat.toENNReal_mono (encard_le_encard_of_injOn ha hi.injOn)
  simpa [multiplicity] using h

theorem multiplicity_ge_near (hf : MDifferentiable Iₙ Iₙ F) {z : E} {a : Fin k → X}
    (hz : ∀ i, F (a i) = z) (hr : ∀ i, a i ∈ regular F) (hi : Function.Injective a) :
    ∀ᶠ y in 𝓝 z, (k : ℝ≥0∞) ≤ multiplicity F y := by
  filter_upwards [nearby_regular_values hf continuous_id hz hr hi] with y hy
  obtain ⟨c,hc,hr',hi'⟩ := hy
  exact multiplicity_ge hc hr' hi'

namespace RegularAtlas

variable (A : RegularAtlas F)

theorem multiplicity_measurable (hf : MDifferentiable Iₙ Iₙ F) (A : RegularAtlas F) :
    Measurable (multiplicity F) := by
  have he : multiplicity F = fun z =>
      ∑' i, (A.target i).indicator (fun _ => (1 : ℝ≥0∞)) z := by
    ext z
    exact (mul_one _).symm.trans (A.count_weight (fun _ => 1) z)
  rw [he]
  exact Measurable.tsum (fun i => measurable_const.indicator (A.target_measurable hf i))

/-- The actual fiber is finite at almost every target point when a
single strictly positive weight has finite Jacobian mass. -/
theorem finite_fibers_ae [SecondCountableTopology X]
    (hf : MDifferentiable Iₙ Iₙ F) {W : E → ℝ≥0∞} (hw : Measurable W)
    (hp : ∀ z, W z ≠ 0) (hm : A.mass W ≠ ∞) :
    ∀ᵐ z : E ∂volume, (F ⁻¹' {z}).Finite := by
  rw [A.mass_eq hf hw] at hm
  filter_upwards [regular_fibers_ae hf,ae_lt_top ((A.multiplicity_measurable hf).mul hw) hm]
    with z hz h
  by_contra hn
  have hi : (regular F ∩ F ⁻¹' {z}).Infinite := by
    rw [inter_eq_right.mpr hz]
    exact hn
  have htop : multiplicity F z = ∞ := by simp [multiplicity,hi.encard_eq]
  exact h.ne (by rw [Pi.mul_apply,htop,ENNReal.top_mul (hp z)])

/-- Localized Jacobian integral. -/
def ballMass (z : E) (r : ℝ) := A.mass ((Metric.ball z r).indicator (fun _ => 1))

theorem ballMass_eq (hf : MDifferentiable Iₙ Iₙ F) (z : E) (r : ℝ) :
    A.ballMass z r = ∫⁻ y in Metric.ball z r, multiplicity F y := by
  have hm : MeasurableSet (Metric.ball z r) := Metric.isOpen_ball.measurableSet
  rw [ballMass,A.mass_eq hf (measurable_const.indicator hm),← lintegral_indicator hm]
  apply lintegral_congr
  intro y
  by_cases h : y ∈ Metric.ball z r
  · simp [h]
  · simp [h]

theorem density_ge (hf : MDifferentiable Iₙ Iₙ F) {z : E} {a : Fin k → X}
    (hz : ∀ i, F (a i) = z) (hr : ∀ i, a i ∈ regular F) (hi : Function.Injective a) :
    ∃ R > (0 : ℝ), ∀ r : ℝ, r ≤ R →
      (k : ℝ≥0∞) * volume (Metric.ball z r) ≤ A.ballMass z r := by
  obtain ⟨R,hR,hb⟩ := Metric.mem_nhds_iff.mp (multiplicity_ge_near hf hz hr hi)
  refine ⟨R,hR,fun r h => ?_⟩
  rw [A.ballMass_eq hf,← setLIntegral_const]
  exact setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y hy =>
    hb (Metric.ball_subset_ball h hy)

/-- Sharp quantitative valence from a local mass bound. -/
theorem regular_fiber_bound (hf : MDifferentiable Iₙ Iₙ F) {z : E} {N : ℕ}
    (h : ∀ R > (0 : ℝ), ∃ r > (0 : ℝ), r ≤ R ∧
      A.ballMass z r ≤ (N : ℝ≥0∞) * volume (Metric.ball z r)) :
    (regular F ∩ F ⁻¹' {z}).Finite ∧ (regular F ∩ F ⁻¹' {z}).ncard ≤ N := by
  refine GrowthFieldGenerators.finite_ncard_of_lists fun {k} a ha => ?_
  obtain ⟨R,hR,hb⟩ := A.density_ge hf (z := z) (a := fun i => (a i).val)
    (fun i => (a i).2.2) (fun i => (a i).2.1) (Subtype.val_injective.comp ha)
  obtain ⟨r,hr,hle,hm⟩ := h R hR
  have hpos := volume.measure_pos_of_mem_nhds (Metric.ball_mem_nhds z hr)
  have hfin : volume (Metric.ball z r) < ∞ := measure_ball_lt_top
  have hn := (ENNReal.mul_le_mul_iff_left hpos.ne' hfin.ne).mp ((hb r hle).trans hm)
  exact_mod_cast hn

end RegularAtlas

end KahlerRigidity.CheegerColding.HolomorphicImage
