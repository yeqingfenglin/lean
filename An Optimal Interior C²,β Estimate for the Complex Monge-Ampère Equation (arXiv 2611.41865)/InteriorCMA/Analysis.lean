import InteriorCMA.Sphere
import InteriorCMA.Viscosity
import InteriorCMA.Determinant
import InteriorCMA.Estimates

/-!
# Applying the contact argument to genuine Green means on complex space

The hypotheses below isolate the analytic inputs to the proof. In
particular, they do not require a determinant estimate for the averaged
Hessian, an eigenvalue bound, or an improved error modulus.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Metric Set MeasureTheory
open scoped ComplexOrder
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
noncomputable section
namespace InteriorCMA

variable {n : ℕ}

def averageHessian (u : ComplexModel n → ℝ) (s : ℝ) := complexHessian (green u s)

/-- Analytic input on B₂. We use a continuous extension of the potential
to ambient space. The identities only use values in B₂. -/
structure GreenLaws (o : ComplexModel n) (u g : ComplexModel n → ℝ) : Prop where
  continuous : Continuous u
  comparison : StrictComparison o u (fun z => g z ^ n)
  usc : ∀ z ∈ ball o 1, UpperSemicontinuousAt (fun z => g z ^ n) z
  smooth : ∀ t, 0 < t → t ≤ 1/2 → ∀ z ∈ ball o 1, ContDiffAt ℝ 2 (green u t) z
  positive : ∀ t, 0 < t → t ≤ 1/2 → ∀ z ∈ closedBall o 1,
    (averageHessian u t z).PosSemidef
  mixed : ∀ t, 0 < t → t ≤ 1/2 → ∀ z ∈ closedBall o 1, ∀ M : Herm n,
    M.PosDef → M.det = 1 → (n:ℝ) * green g t z ≤ (M * averageHessian u t z).trace.re
  submean : ∀ t, 0 < t → t ≤ 1/2 → ∀ z ∈ closedBall o 1, ∀ s ∈ Ioo (0:ℝ) t,
    u z ≤ ballMean u s z ∧ ballMean u s z ≤ sphereMean u t z
  trace_identity : ∀ t, 0 < t → t ≤ 1/2 → ∀ z ∈ closedBall o 1,
    sphereMean u t z - u z = t^2 / (n:ℝ) * (averageHessian u t z).trace.re

/-- Gradient regularity on a specified set, in real Fréchet norm. -/
structure GradientBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (S : Set E) (α K : ℝ) : Prop where
  diff : ∀ z ∈ S, DifferentiableAt ℝ u z
  holder : ∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ u y - fderiv ℝ u x‖ ≤ K * dist y x ^ α

/-- The two density bounds are independent of the small-scale behavior of u. -/
structure RootBound (o : ComplexModel n) (g : ComplexModel n → ℝ) (m M β L : ℝ) : Prop where
  values : ∀ z ∈ closedBall o 1, 0 ≤ g z ∧ g z ≤ M
  lower : ∀ t, 0 < t → t ≤ 1/2 → ∀ z ∈ closedBall o 1,
    m ≤ green g t z ∧ g z - L*t^β ≤ green g t z

variable {o : ComplexModel n} {u g : ComplexModel n → ℝ} {α δ K m M β L : ℝ}

theorem GreenLaws.to_comparison (h : GreenLaws o u g) :
    LowerComparison o u (fun z => g z ^ n) (green u) (averageHessian u) :=
  h.comparison.to_lower h.usc h.smooth

theorem interior_inclusion {E : Type*} [MetricSpace E] {z o : E} {t : ℝ}
    (hz : z ∈ closedBall o 1) (ht : t ≤ 1/2) :
    closedBall z t ⊆ ball o 2 := by
  intro y hy
  apply mem_ball.mpr
  linarith [mem_closedBall.mp hz, mem_closedBall.mp hy, dist_triangle y z o]

/-- The numerical estimates of Lemma 2.1, obtained from the mean identities,
a gradient bound, and the one-sided estimate on the density root. -/
theorem GreenLaws.scales (laws : GreenLaws o u g) (hn : 0 < n)
    (hα : 0 ≤ α) (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L)
    (hM : M^n ≤ K) (hL' : L*n*M^(n-1) ≤ K)
    (grad : GradientBound u (ball o 2) α K) (root : RootBound o g m M β L) :
    ScaleEstimates n o u (fun z => g z ^ n) (green u) (averageHessian u)
      (1-α) β K (m^n/((n:ℝ)*K)^(n-1)) (m^n) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨fun t ht _ => ((continuous_green laws.continuous ht.le).sub
      laws.continuous).continuousOn, ?_, ?_⟩
  · intro z hz
    obtain ⟨hgz,hMz⟩ := root.values z hz
    exact (pow_le_pow_left₀ hgz hMz n).trans hM
  intro t ht ht1 z hz
  have hsub := interior_inclusion hz ht1
  have hz' := hsub (mem_closedBall_self ht.le)
  have hi := radial_integrable laws.continuous z t
  have hlow := green_lower ht hi (fun s hs => (laws.submean t ht ht1 z hz s hs).1)
  have hhigh := green_upper ht hi (fun s hs => (laws.submean t ht ht1 z hz s hs).2)
  have hsph := sphere_taylor_upper laws.continuous ht hK.le hα
    (fun y hy => grad.diff y (hsub hy)) (fun y hy => grad.holder z hz' y (hsub hy))
  have htrace := laws.trace_identity t ht ht1 z hz
  have htaylor : sphereMean u t z - u z ≤ K*t^(2-(1-α)) := by
    rw [show 2-(1-α) = 1+α by ring]
    exact hsph
  have htr : (averageHessian u t z).trace.re ≤ (n:ℝ)*K*t^(-(1-α)) := by
    rw [htrace, sub_eq_add_neg (2:ℝ), Real.rpow_add ht, Real.rpow_two] at htaylor
    apply le_of_mul_le_mul_left _ (show 0 < t^2/(n:ℝ) by positivity)
    apply htaylor.trans
    exact le_of_eq (by field_simp)
  have hpsd := laws.positive t ht ht1 z hz
  obtain ⟨hgz,hMz⟩ := root.values z hz
  obtain ⟨hgm,hge⟩ := root.lower t ht ht1 z hz
  have hgp := hm.trans_le hgm
  have hd := mixed_trace_det hn hpsd hgp.le (laws.mixed t ht ht1 z hz)
  have hfloor := (pow_le_pow_left₀ hm.le hgm n).trans hd
  have hpos : (averageHessian u t z).PosDef := by
    apply hpsd.posDef_iff_isUnit.mpr
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    intro he
    rw [he, Complex.zero_re] at hfloor
    exact (pow_pos hm n).not_ge hfloor
  have hdef : g z ^ n - K*t^β ≤ (averageHessian u t z).det.re := by
    have hroot := root_deficit (n := n) hgz hgp.le hMz (by positivity) hge
    apply le_trans _ (hroot.trans hd)
    linarith [mul_le_mul_of_nonneg_right hL' (show 0 ≤ t^β by positivity)]
  refine ⟨sub_nonneg.mpr hlow, ?_, hpos, hfloor, hdef, scaled_floor hn hK ht hpsd
    hfloor htr, htr, ?_⟩
  · exact (sub_le_sub hhigh le_rfl).trans htaylor
  · rw [← htrace]
    exact sub_le_sub hhigh le_rfl

/-- The ball lower bound in (2.7) supplies the quadratic root data. -/
theorem RootBound.of_ball_means
    (hval : ∀ z ∈ closedBall o 1, 0 ≤ g z ∧ g z ≤ M)
    (hi : ∀ t, 0 < t → t ≤ 1/2 → ∀ z ∈ closedBall o 1,
      IntervalIntegrable (fun s => s * ballMean g s z) volume 0 t)
    (hmean : ∀ s, 0 < s → s ≤ 1/2 → ∀ z ∈ closedBall o 1,
      m ≤ ballMean g s z ∧ g z - L*s^2/(4*((n:ℝ)+1)) ≤ ballMean g s z) :
    RootBound o g m M 2 (L/(8*((n:ℝ)+1))) := by
  refine ⟨hval, ?_⟩
  intro t ht ht1 z hz
  have hint := hi t ht ht1 z hz
  refine ⟨green_lower ht hint (fun s hs =>
    (hmean s hs.1 (hs.2.le.trans ht1) z hz).1), ?_⟩
  have h := green_quadratic_lower ht hint (L := L/(4*((n:ℝ)+1))) (by
    intro s hs
    rw [div_mul_eq_mul_div]
    exact (hmean s hs.1 (hs.2.le.trans ht1) z hz).2)
  rw [Real.rpow_two]
  apply le_trans _ h
  exact le_of_eq (by field_simp; ring)

/-- Taking positive n-th roots preserves the modulus, with a slightly
larger constant than the mean-value estimate in the paper. -/
theorem root_difference {a b m e : ℝ} (hn : 0 < n) (hm : 0 < m) (hb : m ≤ b)
    (he : 0 ≤ e) (hd : a^n - b^n ≤ e) :
    a - b ≤ e / m^(n-1) := by
  rcases le_total a b with ha | ha
  · exact (sub_nonpos.mpr ha).trans (by positivity)
  have hb0 := hm.trans_le hb
  rw [le_div_iff₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hb (n-1))
    (sub_nonneg.mpr ha)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0.le ha (n-1))
    (hb0.trans_le ha).le
  rw [← pow_succ' a (n-1), Nat.sub_add_cancel hn] at h2
  have heq : b*b^(n-1) = b^n := by rw [← pow_succ', Nat.sub_add_cancel hn]
  linarith

theorem RootBound.of_holder (hn : 0 < n) (hm : 0 < m) (hL : 0 ≤ L) (hβ : 0 < β)
    (hg : Continuous g) (hval : ∀ z ∈ ball o 2, m ≤ g z ∧ g z ≤ M)
    (hf : ∀ x ∈ ball o 2, ∀ y ∈ ball o 2, g x ^ n - g y ^ n ≤ L * dist y x ^ β) :
    RootBound o g m M β (L/m^(n-1)) := by
  have hin : closedBall o 1 ⊆ ball o 2 := closedBall_subset_ball (by norm_num)
  refine ⟨fun z hz => ⟨hm.le.trans (hval z (hin hz)).1, (hval z (hin hz)).2⟩, ?_⟩
  intro t ht ht1 z hz
  have hsub := interior_inclusion hz ht1
  constructor
  · apply green_lower ht (radial_integrable hg z t)
    intro s hs
    have hi : IntegrableOn (fun y => g (z+s • y)) (closedBall (0:ComplexModel n) 1) volume :=
      ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
    obtain ⟨y,hy,hav⟩ := exists_le_setAverage
      (measure_closedBall_pos volume (0:ComplexModel n) zero_lt_one).ne' measure_closedBall_lt_top.ne hi
    exact (hval _ (hsub (shifted_mem hs hy))).1.trans hav
  · apply green_holder_lower hg ht (by positivity) hβ.le
    intro y hy
    rw [div_mul_eq_mul_div]
    exact root_difference hn hm (hval y (hsub hy)).1 (by positivity)
      (hf z (hin hz) y (hsub hy))

end InteriorCMA
