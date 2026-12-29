import CheegerColding.PowerMoments
import CheegerColding.CapTest

/-!
# The radial comparison error vanishes under power growth

The Euclidean part cancels between moments of orders zero, one and
two. The curvature correction tends to zero at any fixed radius.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

theorem integral_capError {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (o : X) (n : ℕ) (k R : ℝ) :
    let d := ((n-1:ℕ):ℝ)*k*R
    (∫ x in ball o R, capError n k R (dist o x) ∂μ) =
      ((n:ℝ)+d)*R^2 * μ.real (ball o R) -
      (2*((n:ℝ)+1+d)*R)*(∫ x in ball o R, dist o x ^ 1 ∂μ) +
      ((n:ℝ)+2+d)*(∫ x in ball o R, dist o x ^ 2 ∂μ) := by
  intro d
  have he (x : X) (hx : x ∈ ball o R) : capError n k R (dist o x) =
      ((n:ℝ)+d)*R^2 - 2*((n:ℝ)+1+d)*R*dist o x ^ 1 + ((n:ℝ)+2+d)*dist o x ^ 2 := by
    have hr : dist o x ≤ R := by rw [dist_comm]; exact (mem_ball.mp hx).le
    rw [capError,capDivergence_of_le hr,radialCap_of_le hr]
    unfold d
    ring
  have hi : IntegrableOn (fun _ => ((n:ℝ)+d)*R^2) (ball o R) μ :=
    integrableOn_const measure_ball_lt_top.ne
  have hj := (integrableOn_dist_pow μ o R 1).const_mul (2*((n:ℝ)+1+d)*R)
  have hl := (integrableOn_dist_pow μ o R 2).const_mul ((n:ℝ)+2+d)
  have hsub : IntegrableOn (fun x => ((n:ℝ)+d)*R^2 - 2*((n:ℝ)+1+d)*R*dist o x ^ 1)
      (ball o R) μ := hi.sub hj
  rw [setIntegral_congr_fun measurableSet_ball he,integral_add hsub hl,
    integral_sub hi hj,setIntegral_const,smul_eq_mul,integral_const_mul,integral_const_mul]
  ring

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, ProperSpace (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
  {μ : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasureOnCompacts (μ i)] {w : ℕ → ℝ}
  {n : ℕ} {c R : ℝ} {k : ℕ → ℝ}

theorem tendsto_capError (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ r : ℝ, 0 < r → Tendsto (fun i => w i * (μ i).real (ball (p i) r))
      atTop (𝓝 (c*r^n))) (hk : Tendsto k atTop (𝓝 0)) (hR : 0 < R) :
    Tendsto (fun i => w i * ∫ x in ball (p i) R, capError n (k i) R (dist (p i) x) ∂μ i)
      atTop (𝓝 0) := by
  let d (i : ℕ) := ((n-1:ℕ):ℝ)*k i*R
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa using ((hk.const_mul ((n-1:ℕ):ℝ)).mul_const R)
  have h₀ := ((hd.const_add (n:ℝ)).mul_const (R^2)).mul (hv R hR)
  have h₁ := (((hd.const_add ((n:ℝ)+1)).const_mul 2).mul_const R).mul
    (tendsto_dist_moment hw hv hR 1)
  have h₂ := (hd.const_add ((n:ℝ)+2)).mul (tendsto_dist_moment hw hv hR 2)
  convert ((h₀.sub h₁).add h₂) using 2
  · rw [integral_capError]
    unfold d
    ring
  · simp only [Nat.cast_one,Nat.cast_ofNat,pow_add]
    field_simp
    ring

end CheegerColding