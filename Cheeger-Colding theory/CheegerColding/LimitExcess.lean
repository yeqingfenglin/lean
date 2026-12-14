import CheegerColding.AbreschGromoll
import CheegerColding.RicciLimit

/-!
# The Abresch–Gromoll estimate on a possibly collapsed limit

An exact zero of the limit excess typically lifts only to approximate
zeros on the sources. On each fixed annulus the Euclidean exponent can
still be used, since its strict trace margin absorbs the curvature error.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open PoincareMT Filter Metric Set
open scoped Manifold ContDiff Bundle Topology

namespace CheegerColding

variable {m j : ℕ} {k : ℕ → ℝ}

/-- Uniform strictness for all radii in the same annulus. -/
private theorem trace_eventually (hj : 0 < j) (hjm : (m:ℝ) ≤ (j:ℝ)+1)
    (hk : Tendsto k atTop (𝓝 0)) (hk₀ : ∀ i, 0 ≤ k i)
    {c R B : ℝ} (hc : 0 < c) (hR : 0 < R) (hB : 0 < B) :
    ∀ᶠ i in atTop, ∀ t : ℝ, c < t → t < R →
      2*(m:ℝ)*(B + k i) < deriv (radialProfile j R B) t * ((m:ℝ)/t + m*k i) +
        deriv (deriv (radialProfile j R B)) t := by
  let A := (j:ℝ)*(2*B*R^(j+2))/c^(j+1)
  have herror : Tendsto (fun i => (2+A)*(m:ℝ)*k i) atTop (𝓝 0) := by
    simpa using hk.const_mul ((2+A)*(m:ℝ))
  filter_upwards [herror.eventually (gt_mem_nhds (by positivity : 0 < 2*B))]
    with i hi t ht hr
  have ht₀ := hc.trans ht
  have hs : -A ≤ deriv (radialProfile j R B) t := by
    rw [radialProfile.first j R B ht₀,neg_div]
    have h : (j:ℝ)*(2*B*R^(j+2))/t^(j+1) ≤ A := by unfold A; gcongr
    linarith only [h,show 0 < 2*B*t by positivity]
  have htr := radialProfile.trace (m := m) hj hB ht₀ hr (le_refl (0:ℝ)) (by simpa using hjm)
  have hmk := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (hk₀ i)
  linarith only [htr,hi,mul_le_mul_of_nonneg_right hs hmk]

variable {Y : Type*} [MetricSpace Y] {o : Y} {X : ℕ → Type*} [∀ i, MetricSpace (X i)]
  {p : ∀ i, X i} (L : PointedLimit o X p)

include L

/-- Comparison in the limit does not require a selected segment on any source. -/
theorem PointedLimit.excess_comparison (hm : 2 ≤ m) (M : ∀ i, RicciModel m (k i) (X i))
    (hk : Tendsto k atTop (𝓝 0)) : HasExcessComparison m Y := by
  intro a b x y R T c hT ha hb hc hxy hR hz
  let P := radialProfile (m-1) R (1/T)
  have hj : 0 < m-1 := by omega
  have hB : 0 < 1/T := by positivity
  have hgap : P R < P (dist x y) - excess a b y := by
    rw [hz,sub_zero]
    exact radialProfile.strictAnti hj hB ⟨hxy,hR.le⟩ ⟨hxy.trans hR,le_rfl⟩ hR
  have hP : ContinuousAt P (dist x y) :=
    (radialProfile.smooth _ _ _).continuousOn.continuousAt (Ioi_mem_nhds hxy)
  have hw := ((hP.tendsto.comp (L.dist_tendsto x y)).sub (L.excess_tendsto a b y)).eventually
    (lt_mem_nhds hgap)
  have htr := trace_eventually (m := m) hj
    (by rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp) hk (fun i => (M i).nonneg)
    hc (hxy.trans hR) hB
  have ht := ((L.excess_tendsto a b y).add_const (2*c)).add_const
    (2*(1/T)*R^(m-1+2)/c^(m-1))
  rw [hz,zero_add] at ht
  refine le_of_tendsto_of_tendsto (L.excess_tendsto a b x) ht ?_
  filter_upwards [htr,hw,(L.dist_tendsto a x).eventually (lt_mem_nhds ha),
    (L.dist_tendsto b x).eventually (lt_mem_nhds hb),
    (L.dist_tendsto x y).eventually (gt_mem_nhds hR)] with i hti hwi hai hbi hri
  let _ := (M i).connected
  let _ := (M i).charts
  let _ := (M i).smooth
  exact annular_comparison_of_trace (M i).D (by omega) (M i).complete (M i).intrinsic
    (M i).nonneg (M i).ricci hj hB hT hai.le hbi.le hti hc hri (fun _ => hwi)

/-- The dimension here is the dimension of the sources, even under collapse. -/
theorem PointedLimit.abresch_gromoll (hm : 2 ≤ m) (M : ∀ i, RicciModel m (k i) (X i))
    (hk : Tendsto k atTop (𝓝 0)) {a b x y : Y} (hy : dist a y + dist y b = dist a b)
    (hs : 0 < min (dist a x) (dist b x)) :
    excess a b x ≤ 8 * (dist x y ^ (m+1) / min (dist a x) (dist b x)) ^ (m:ℝ)⁻¹ :=
  HasExcessComparison.bound (L.excess_comparison hm M hk) hm hy hs

end CheegerColding
