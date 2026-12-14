import CheegerColding.AnnularComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Abresch–Gromoll excess estimate in nonnegative Ricci curvature

The estimate is stated for any point y between the poles. For the usual
height of a triangle take a nearest point on a minimizing segment. The
power form avoids division when a pole coincides with the vertex.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open PoincareMT Filter Metric Set
open scoped Manifold ContDiff Bundle Topology

namespace CheegerColding

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

private theorem coeff_bound {m : ℕ} (hm : 2 ≤ m) :
    8 * (4:ℝ)^(m-1) * (6/5:ℝ)^(m+1) ≤ 8^m := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hm
  rw [ha, show 2+a-1 = 1+a by omega, show 2+a+1 = 3+a by omega,
    pow_add,pow_add,pow_add]
  have h : (4:ℝ)^a * (6/5:ℝ)^a ≤ 8^a := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  nlinarith only [h,show (0:ℝ) ≤ 8^a by positivity]

private theorem power_bound {m : ℕ} (hm : 2 ≤ m) {s h e : ℝ} (hs : 0 < s)
    (he : 0 < e) (hcomp : e ≤ 2*(e/4) + 2*(2/s)*(6/5*h)^(m+1)/(e/4)^(m-1)) (hh : 0 ≤ h) :
    e^m * s ≤ 8^m * h^(m+1) := by
  have hc : e/2 ≤ 2*(2/s)*(6/5*h)^(m+1)/(e/4)^(m-1) := by linarith only [hcomp]
  rw [le_div_iff₀ (by positivity), div_pow, mul_pow] at hc
  field_simp at hc
  have h₁ : e^m * s ≤ (8 * 4^(m-1) * (6/5:ℝ)^(m+1)) * h^(m+1) := by
    rw [show e^m = e^(m-1)*e by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ m)]]
    linarith only [hc]
  exact h₁.trans (mul_le_mul_of_nonneg_right (coeff_bound hm) (pow_nonneg hh _))

/-- The comparison principle needed for the classical estimate.
Only the nondegenerate case of a strictly interior witness is used.
This form is stable under pointed convergence as the curvature error vanishes. -/
def HasExcessComparison (m : ℕ) (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ {p q x y : Y} {R L c : ℝ}, 0 < L → R + L < dist p x → R + L < dist q x →
    0 < c → 0 < dist x y → dist x y < R → excess p q y = 0 →
    excess p q x ≤ 2*c + 2*(1/L)*R^(m-1+2) / c^(m-1)

/-- At zero curvature error we can use the Euclidean exponent directly. -/
theorem excess_comparison
    (D : LeviCivitaData g) (hm : 2 ≤ m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hRic : ∀ y v, 0 ≤ D.ricci y v v) :
    HasExcessComparison m X := by
  intro p q x y R L c hL hp hq hsmall hxy hR hz
  have hdim : (m:ℝ) + m*0*R ≤ ((m-1:ℕ):ℝ)+1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
  have hcomp := annular_comparison D (by omega) hc hd (le_refl (0:ℝ))
    (fun y v => by simpa using hRic y v) (by omega : 0 < m-1) (by positivity : 0 < 1/L)
    hdim hL hp.le hq.le (by rw [add_zero]) hsmall hR
  rw [hz,zero_add,sub_zero] at hcomp
  exact hcomp fun _ => radialProfile.strictAnti (by omega) (by positivity) ⟨hxy,hR.le⟩
    ⟨hxy.trans hR,le_rfl⟩ hR

namespace HasExcessComparison

variable {Y : Type*} [MetricSpace Y]

/-- Real dimension m+1 ≥ 3. Here s is the minimum of the two pole
distances at the vertex, and the height is bounded by dist x y. -/
theorem power (H : HasExcessComparison m Y) (hm : 2 ≤ m)
    {p q x y : Y} (hy : dist p y + dist y q = dist p q) :
    excess p q x ^ m * min (dist p x) (dist q x) ≤ 8^m * dist x y ^ (m+1) := by
  let s := min (dist p x) (dist q x)
  let h := dist x y
  let e := excess p q x
  have hs : 0 ≤ s := le_min dist_nonneg dist_nonneg
  have hbase : e ≤ 2*h := excess_le_of_between hy
  have he : 0 ≤ e := excess_nonneg p q x
  have hh : 0 ≤ h := dist_nonneg
  change e^m * s ≤ 8^m * h^(m+1)
  rcases he.eq_or_lt with hz|hpos
  · rw [← hz,zero_pow (by omega : m ≠ 0),zero_mul]; positivity
  have hh' : 0 < h := by linarith
  rcases le_or_gt s (4*h) with hs'|hs'
  · have hh₁ : (4:ℝ) ≤ 4^m := by
      simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 4 by norm_num) (by omega : 1 ≤ m)
    calc
      e^m * s ≤ (2*h)^m * (4^m*h) := by gcongr; exact hs'.trans (by gcongr)
      _ = _ := by rw [mul_pow,pow_succ,show (8:ℝ) = 2*4 by norm_num,mul_pow]; ring
  have hs₀ : 0 < s := lt_trans (by positivity) hs'
  let R := 6/5*h
  have hR : dist x y < R := by change h < 6/5*h; linarith
  have hr : R+s/2 < s := by unfold R; linarith
  have h₀ := H (half_pos hs₀) (hr.trans_le (min_le_left _ _)) (hr.trans_le (min_le_right _ _))
    (by positivity : 0 < e/4) hh' hR (excess_eq_zero_iff.mpr hy)
  rw [show m-1+2 = m+1 by omega, show 1/(s/2) = 2/s by ring] at h₀
  exact power_bound hm hs₀ hpos h₀ hh

/-- The classical estimate with constant eight. -/
theorem bound (H : HasExcessComparison m Y) (hm : 2 ≤ m)
    {p q x y : Y} (hy : dist p y + dist y q = dist p q)
    (hs : 0 < min (dist p x) (dist q x)) :
    excess p q x ≤ 8 * (dist x y ^ (m+1) / min (dist p x) (dist q x)) ^ (m:ℝ)⁻¹ := by
  have h := H.power hm (x := x) hy
  rw [mul_comm,← div_le_iff₀ (by norm_num : (0:ℝ) < 8),
    Real.le_rpow_inv_iff_of_pos (div_nonneg (excess_nonneg _ _ _) (by norm_num))
      (by positivity) (by exact_mod_cast (show 0 < m by omega)), Real.rpow_natCast, div_pow,
      div_le_div_iff₀ (by positivity) hs, mul_comm _ ((8:ℝ)^m)]
  exact h

end HasExcessComparison

/-- Real dimension m+1 ≥ 3. Here s is the minimum of the two pole
distances at the vertex, and the height is bounded by dist x y. -/
theorem abresch_gromoll_power
    (D : LeviCivitaData g) (hm : 2 ≤ m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hRic : ∀ y v, 0 ≤ D.ricci y v v)
    {p q x y : X} (hy : dist p y + dist y q = dist p q) :
    excess p q x ^ m * min (dist p x) (dist q x) ≤ 8^m * dist x y ^ (m+1) :=
  HasExcessComparison.power (excess_comparison D hm hc hd hRic) hm hy

/-- The classical estimate with constant eight. -/
theorem abresch_gromoll
    (D : LeviCivitaData g) (hm : 2 ≤ m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hRic : ∀ y v, 0 ≤ D.ricci y v v)
    {p q x y : X} (hy : dist p y + dist y q = dist p q)
    (hs : 0 < min (dist p x) (dist q x)) :
    excess p q x ≤ 8 * (dist x y ^ (m+1) / min (dist p x) (dist q x)) ^ (m:ℝ)⁻¹ :=
  HasExcessComparison.bound (excess_comparison D hm hc hd hRic) hm hy hs

end CheegerColding
