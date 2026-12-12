import CriticalMT.DiscGreenArea
import KEBall.BrezisMerleDiscMass

/-! # The sharp weak estimate with an upper bound for the mass

The mass adjustment is adapted from KE-ball-symmetry-lean (Apache 2.0).
-/

set_option autoImplicit false

open Filter KEBall KEBall.BrezisMerle MeasureTheory Metric Set
open scoped ContDiff ENNReal Laplacian Topology

namespace CriticalMT

theorem disc_normalize {S : Set (E 1)} {B : ℝ} (h : (volume S).toReal ≤ Real.exp 1 * Real.pi * B) :
    (volume0 1 S).toReal ≤ Real.exp 1 * B := by
  rw [volume0, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [Nat.factorial_one, Nat.cast_one, pow_one]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 / Real.pi)).trans
  have hp := Real.pi_pos
  field_simp
  exact le_rfl

/-- The ordinary area bound when the actual mass is bounded from above. -/
theorem disc_weak_area {u : E 1 → ℝ} (hu : ContDiff ℝ 2 u)
    {δ : ℝ} (hBoundary : ∀ x ∈ unitSphere 1, -δ ≤ u x)
    (hΔ : ∀ x ∈ unitBall 1, 0 ≤ Δ u x)
    {t b : ℝ} (ht : 0 < t) (hMass : discMass u ≤ t)
    {S : Set (E 1)} (hS : MeasurableSet S) (hSB : S ⊆ unitBall 1)
    (hsub : ∀ x ∈ S, u x + δ ≤ -b) :
    (volume S).toReal ≤ Real.exp 1 * Real.pi * Real.exp (-b / t) := by
  let d := t - discMass u
  let q : E 1 → ℝ := fun x => ‖x‖ ^ 2 - 1
  let w : E 1 → ℝ := fun x => u x + d • q x
  have hb : 0 ≤ d := sub_nonneg.mpr hMass
  have hq : ContDiff ℝ 2 q := (contDiff_norm_sq ℝ).sub contDiff_const
  have hw : ContDiff ℝ 2 w := hu.add (hq.const_smul _)
  have hwle (x : E 1) (hx : x ∈ closedUnitBall 1) : w x ≤ u x := by
    have hx₁ : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    change u x + d * (‖x‖ ^ 2 - 1) ≤ u x
    linarith [mul_nonpos_of_nonneg_of_nonpos hb
      (show ‖x‖ ^ 2 - 1 ≤ 0 by nlinarith [norm_nonneg x])]
  have hwBoundary (x : E 1) (hx : x ∈ unitSphere 1) : -δ ≤ w x := by
    have hx₁ : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    simpa [w, q, hx₁] using hBoundary x hx
  have hwΔ (x : E 1) : Δ w x = Δ u x + 4 * d := by
    change Δ (u + d • q) x = _
    have hq' : ContDiff ℝ 2 (d • q) := hq.const_smul d
    rw [hu.contDiffAt.laplacian_add hq'.contDiffAt,
      InnerProductSpace.laplacian_smul _ hq.contDiffAt, smul_eq_mul,
      show Δ q x = 4 from laplacian_disc_quadratic x]
    ring
  have hBall : (volume : Measure (E 1)).real (unitBall 1) = Real.pi := by
    rw [measureReal_def, volume_unitBall 1 (by decide)]
    simp [ENNReal.toReal_ofReal, Real.pi_pos.le]
  have hwMass : discMass w = t := by
    unfold discMass
    simp_rw [hwΔ]
    have huΔ : IntegrableOn (Δ u) (unitBall 1) :=
      ((continuous_laplacian hu).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : E 1) 1)).mono_set ball_subset_closedBall
    rw [integral_add huΔ (integrableOn_const (C := 4 * d) measure_ball_lt_top.ne),
      setIntegral_const, hBall, smul_eq_mul]
    dsimp only [d, discMass]
    have hp := Real.pi_pos
    field_simp
    ring
  have hh := disc_green_exact hw hwBoundary
    (fun x hx => by rw [hwΔ]; linarith [hΔ x hx]) (hwMass.symm ▸ ht) hS hSB
    (fun x hx => (add_le_add (hwle x (ball_subset_closedBall (hSB hx))) le_rfl).trans (hsub x hx))
  rwa [hwMass] at hh

/-- The normalized area of a sublevel for a smooth subharmonic function. -/
theorem disc_weak_smooth {u : E 1 → ℝ} (hu : ContDiff ℝ 2 u)
    {δ : ℝ} (hBoundary : ∀ x ∈ unitSphere 1, -δ ≤ u x)
    (hΔ : ∀ x ∈ unitBall 1, 0 ≤ Δ u x)
    {t b : ℝ} (ht : 0 < t) (hMass : discMass u ≤ t)
    {S : Set (E 1)} (hS : MeasurableSet S) (hSB : S ⊆ unitBall 1)
    (hsub : ∀ x ∈ S, u x + δ ≤ -b) :
    (volume0 1 S).toReal ≤ Real.exp 1 * Real.exp (-b / t) :=
  disc_normalize (disc_weak_area hu hBoundary hΔ ht hMass hS hSB hsub)

end CriticalMT

