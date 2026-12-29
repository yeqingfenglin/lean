import CheegerColding.CapMoments
import CheegerColding.TorsionEnergy

/-!
# Decay of the integral torsion bound

This conclusion is purely measure theoretic and works on varying
proper spaces. It will be used with Riemannian volume.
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
  {m : ℕ} {k ε : ℕ → ℝ} {c R : ℝ}

theorem tendsto_torsionMomentBound (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ r : ℝ, 0 < r → Tendsto (fun i => w i * (μ i).real (ball (p i) r))
      atTop (𝓝 (c*r^(m+1)))) (hk : Tendsto k atTop (𝓝 0))
    (he : Tendsto ε atTop (𝓝 0)) (hR : 0 < R) :
    Tendsto (fun i => w i * torsionMomentBound m (k i) R (ε i) (μ i) (p i))
      atTop (𝓝 0) := by
  have h₀ := (tendsto_dist_moment hw hv hR 2).const_mul (1+((m:ℝ)+1)/2)
  have h₁ := (hv R hR).mul ((he.sub_const (R^2/2)).const_mul ((m:ℝ)+1))
  have h₂ := ((tendsto_capError hw hv hk (show 0 < 2*R by positivity)).const_mul
    (torsionBound m R / R^2)).const_mul 2
  convert ((h₀.add h₁).add h₂) using 2
  · unfold torsionMomentBound
    ring
  · simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_add,mul_zero,add_zero]
    field_simp
    ring

omit [∀ i, BorelSpace (X i)] in
theorem eventually_far_point (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ r : ℝ, 0 < r → Tendsto (fun i => w i * (μ i).real (ball (p i) r))
      atTop (𝓝 (c*r^(m+1)))) (hc : 0 < c) (hR : 0 < R) :
    ∀ᶠ i in atTop, ∃ z, 3*R ≤ dist z (p i) := by
  have ht : c*(3*R)^(m+1) < c*(4*R)^(m+1) := by
    gcongr; linarith
  filter_upwards [((hv (4*R) (by positivity)).sub
    (hv (3*R) (by positivity))).eventually (lt_mem_nhds (sub_pos.mpr ht))] with i hi
  by_contra! hn
  exact (sub_pos.mp hi).not_ge (mul_le_mul_of_nonneg_left (measureReal_mono
    (fun x _ => mem_ball.mpr (hn x))) (hw i))

end CheegerColding