import CheegerColding.FluxGreen
import CheegerColding.FluxTaylor

/-!
# Error in the radial flux of one harmonic coordinate

Freeze the initial linear part of a coordinate along a minimizing
segment. Both terms in the flux can be compared to this linear
part at a cost of the radius times the average Hessian norm.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate
open scoped ENNReal

def fluxConstant (n : ℕ) (M : ℝ) : ℝ := (1 + 2*n) * (2:ℝ)^n * (2*M)

theorem fluxConstant_nonneg (n : ℕ) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ fluxConstant n M := by
  unfold fluxConstant
  positivity

private theorem product_remainder {w a b d M T : ℝ} (hT : 0 ≤ T)
    (hw : |w - a| ≤ d^2*T) (hb : |b - a| ≤ d^2*T)
    (ha : |a| ≤ M*d) (hb' : |b| ≤ M*d) :
    |w*b - a^2| ≤ 2*M*d^3*T := by
  rw [show w*b - a^2 = (w-a)*b + (b-a)*a by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul hw hb' (abs_nonneg _) (by positivity))
    (mul_le_mul hb ha (abs_nonneg _) (by positivity))).trans_eq (by ring)

private theorem radial_remainder {d w a r M T : ℝ} (hd : 0 ≤ d)
    (hz : d = 0 → w = 0)
    (he : |w*(d*r) - a^2| ≤ 2*M*d^3*T) :
    |w*r - a^2/d| ≤ 2*M*d^2*T := by
  rcases hd.eq_or_lt with h | h
  · simp [hz h.symm,← h]
  apply le_of_mul_le_mul_left _ h
  have hd' := abs_mul d (w*r - a^2/d)
  rw [abs_of_pos h] at hd'
  rw [← hd',mul_sub,mul_div_cancel₀ _ h.ne',mul_left_comm d w]
  exact he.trans_eq (by ring)

theorem flux_remainder {n : ℕ} {d s w r a u M T : ℝ} (hs : 0 < s) (hd : 0 ≤ d)
    (hds : d < s) (ha : d ≠ s/2) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (he : |u-1| ≤ 2*M*d*T) (hr : |w*r - a^2/d| ≤ 2*M*d^2*T) :
    |fluxCut n s d * u + deriv (fluxCut n s) d * (w*r) -
      (fluxCut n s d + deriv (fluxCut n s) d * (a^2/d))| ≤
        fluxConstant n M * (s / s^n) * T := by
  let C := ((s/2)^n)⁻¹
  have hb : |deriv (fluxCut n s) d| * d ≤ 2*n*C := by
    rw [mul_comm,← abs_of_nonneg hd,← abs_mul,abs_of_nonneg hd]
    exact (fluxCut_deriv n hs hds.ne ha).2.2
  have h₁ := mul_le_mul (abs_fluxCut_le n hs d) he (abs_nonneg _) (by positivity)
  have h₂ : |deriv (fluxCut n s) d| * |w*r-a^2/d| ≤ 2*n*C*(2*M*d*T) := by
    apply (mul_le_mul_of_nonneg_left hr (abs_nonneg _)).trans
    exact (show |deriv (fluxCut n s) d| * (2*M*d^2*T) =
      |deriv (fluxCut n s) d| *d*(2*M*d*T) by ring).trans_le
      (mul_le_mul_of_nonneg_right hb (by positivity))
  have hc : C = 2^n / s^n := by unfold C; rw [div_pow,inv_div]
  rw [show fluxCut n s d*u + deriv (fluxCut n s) d*(w*r) -
      (fluxCut n s d + deriv (fluxCut n s) d*(a^2/d)) =
      fluxCut n s d*(u-1) + deriv (fluxCut n s) d*(w*r-a^2/d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  refine (add_le_add h₁ h₂).trans ?_
  change C*(2*M*d*T)+2*n*C*(2*M*d*T) ≤ _
  calc
    _ ≤ C*(2*M*s*T)+2*n*C*(2*M*s*T) := by
      have hC : 0 ≤ C := by unfold C; positivity
      have := hds.le
      gcongr
    _ = _ := by rw [hc,fluxConstant]; ring

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}
  {p x : X} {γ : ℝ → X} {u E : X → ℝ} {M s : ℝ}

theorem SmoothSegment.flux_error (h : SmoothSegment g p x γ) (hpx : RegularRay g p x)
    (D : LeviCivitaData g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ u)
    (hs : 0 < s) (hx : dist p x < s) (hx' : dist p x ≠ s/2)
    (hM : 0 ≤ M) (he : Continuous E) (hn : ∀ y, 0 ≤ E y)
    (hu₀ : energy D u p = 1)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, g.tangentNorm (γ t) (D.gradient u (γ t)) ≤ M)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, Real.sqrt (hessianSq D u (γ t)) ≤ E (γ t)) :
    |fluxForm D p u s x - (fluxCut (m+1) s (dist p x) +
      deriv (fluxCut (m+1) s) (dist p x) * ((deriv (u ∘ γ) 0)^2 / dist p x))| ≤
      fluxConstant (m+1) M * (s / s^(m+1)) *
        (timeCost (fun z => ENNReal.ofReal (E z)) p x).toReal := by
  have hv (t : ℝ) (ht : t ∈ Icc 0 1) :=
    (h.velocity_le D hu ht).trans (mul_le_mul_of_nonneg_right (hl t ht) dist_nonneg)
  have h₁ := h.energy_change hpx.1 D hu hM he hn hl hb
  rw [hu₀] at h₁
  obtain ⟨h₂,h₃⟩ := h.first_order hpx.1 D hu he hn hb
  have h₄ := product_remainder ENNReal.toReal_nonneg h₃ h₂
    (hv 0 ⟨le_rfl,zero_le_one⟩) (hv 1 ⟨zero_le_one,le_rfl⟩)
  rw [h.radial_deriv D hd hpx hu] at h₄
  exact flux_remainder hs dist_nonneg hx hx' hM ENNReal.toReal_nonneg h₁
    (radial_remainder dist_nonneg (by intro h; rw [dist_eq_zero.mp h,sub_self]) h₄)

end CheegerColding
