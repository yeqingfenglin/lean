import InteriorCMA.VectorGreen

/-!
# Commuting Green averages

The product formula for the average separates the two radii. At a fixed
centre the joint integrand is continuous on a compact product, so Fubini
applies without a global bound on the potential.
-/
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace InteriorCMA.Regularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {u : E → ℝ}

private theorem G_pair (u : E → ℝ) (t s : ℝ) (x : E) :
    G (G u s) t x =
      factor E t * (factor E s * ∫ z in region E t, ∫ w in region E s,
        z.1 * (w.1 * u (x + z.1 • z.2 + w.1 • w.2))) := by
  simp only [G, smul_eq_mul, integral_const_mul]
  simp_rw [mul_left_comm _ (factor E s), integral_const_mul]
  exact mul_left_comm _ _ _

/-- Green averages at two positive radii commute. -/
theorem G_commute (hu : Continuous u) {t s : ℝ} (_ht : 0 < t) (_hs : 0 < s) :
    G (G u s) t = G (G u t) s := by
  funext x
  let F (z w : ℝ × E) := z.1 * (w.1 * u (x + z.1 • z.2 + w.1 • w.2))
  have hc : Continuous F.uncurry := by unfold F Function.uncurry; fun_prop
  have hi : Integrable F.uncurry
      ((volume.restrict (region E t)).prod (volume.restrict (region E s))) := by
    rw [Measure.prod_restrict]
    exact hc.continuousOn.integrableOn_compact ((compact_region E t).prod (compact_region E s))
  rw [G_pair, G_pair, integral_integral_swap hi, mul_left_comm]
  congr 2
  apply integral_congr_ae
  filter_upwards with w
  apply integral_congr_ae
  filter_upwards with z
  exact congrArg (fun a => z.1 * (w.1 * u a))
    (add_right_comm x (z.1 • z.2) (w.1 • w.2)) |>.trans (mul_left_comm _ _ _)

/-- Two successive Green averages at one radius commute with a pair at
another radius. This is the exchange used in the gradient estimate. -/
theorem GG_commute (hu : Continuous u) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    G (G (G (G u s) s) t) t = G (G (G (G u t) t) s) s := by
  rw [G_commute (continuous_G hu s) ht hs, G_commute hu ht hs,
    G_commute (continuous_G (continuous_G hu t) s) ht hs,
    G_commute (continuous_G hu t) ht hs]

end InteriorCMA.Regularity
