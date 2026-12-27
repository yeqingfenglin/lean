import InteriorCMA.BlockEstimates
import InteriorCMA.PotentialLimit

/-!
# The C¹,¹ conclusion from (4.17)

First pass to the distributional limit at a fixed finite number of scales,
then let the innermost radius go to zero. A coarse smooth term completes
the telescoping sum. The quantitative constant is chosen before the
potential, density or points.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
open Metric Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace ContDiff
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace InteriorCMA
namespace Poisson
open InteriorCMA.Annuli

variable {n : ℕ} {o : ComplexModel n} {u : ComplexModel n → ℝ}
  {H M U A : ℝ}

theorem rect_difference_limit (hU : 0 ≤ U) (hu : Continuous u)
    (hb : ∀ z ∈ ball o 2, |u z| ≤ U)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ N : ℕ, Rect
      (fun x => ∑ j ∈ Finset.range N, piece (kernel n) (scale j) (normalized u t) x)
      o A) :
    Rect (fun x => (u x * (∫ y : ComplexModel n, rho n y) - approx n (scale 0) u x) /
      (8*((n:ℝ)+1))) o A := by
  have hr (N : ℕ) : Rect (fun x => (approx n (scale N) u x - approx n (scale 0) u x) /
      (8*((n:ℝ)+1))) o A :=
    Rect.limit (h.mono fun t ht => ht N) (fun x _ => blocks_limit hu x N)
  apply Rect.limit (l := atTop) (Eventually.of_forall hr)
  intro x hx
  exact ((tendsto_approx n hu hU hb hx).sub_const _).div_const _

/-- The second half of Section 4.2, independent of Monge–Ampère data.
Only the bound for the Green quotient and (4.17) enter the singular
part. The size of the original potential controls the coarse term. -/
theorem rect_from_harnack [NeZero n] (o : ComplexModel n)
    (hM : 0 ≤ M) (hH : 0 ≤ H) (hU : 0 ≤ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ComplexModel n → ℝ, Continuous u →
      (∀ z ∈ ball o 2, |u z| ≤ U) →
      (∀ t, 0 < t → t ≤ 1/8 → ∀ z ∈ ball o (3/2),
        0 ≤ normalized u t z ∧ normalized u t z ≤ M) →
      (∀ t, 0 < t → t ≤ 1/8 → ∀ x ∈ ball o 1, WeakHarnack (normalized u t) x H) →
      Rect u o C := by
  obtain ⟨A,hA,ha⟩ := (kernel_bump (E := ComplexModel n) n).exists_bound
  obtain ⟨B,hB,hb⟩ := (rho_bump (E := ComplexModel n) n).exists_bound
  let V := volume.real (ball (0 : ComplexModel n) 1)
  let m := ∫ y : ComplexModel n, rho n y
  let D := 8*((n:ℝ)+1)
  let F := A*V*H*(2*M+1/48)
  let G := B*V*U
  have hm : 0 < m := mass_pos n
  have hV : 0 ≤ V := measureReal_nonneg
  have hD : 0 < D := by unfold D; positivity
  refine ⟨|m⁻¹| * (|D| * F + |((1/8:ℝ)^2)⁻¹| * G), by unfold F G; positivity, ?_⟩
  intro u hu hU' hv hh
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ N : ℕ, Rect
      (fun x => ∑ j ∈ Finset.range N, piece (kernel n) (scale j) (normalized u t) x)
      o F := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/8 by norm_num)] with t h
    have hcont : Continuous (normalized u t) :=
      ((continuous_green hu h.1.le).sub hu).div_const _
    intro N
    apply piece_sum (kernel_bump n) hA ha hH hcont _ (hh t h.1 h.2.le) N
    intro x hx z hz
    apply hv t h.1 h.2.le z
    apply mem_ball.mpr
    linarith [dist_triangle z x o,mem_ball.mp hx,mem_ball.mp hz]
  have r₁ := (rect_difference_limit hU hu hU' ht).scale D
  have r₂ := (fixed_rect (rho_bump n) hB hb hu hU').scale (((1/8:ℝ)^2)⁻¹)
  have r := (r₁.add r₂).scale m⁻¹
  have he (x : ComplexModel n) :
      m⁻¹ * (D * ((u x * m - approx n (scale 0) u x) / D) +
        ((1/8:ℝ)^2)⁻¹ * piece (rho n) (1/8) u x) = u x := by
    rw [mul_div_cancel₀ _ hD.ne']
    unfold approx piece
    rw [show scale 0 = 1/8 by simp [scale]]
    field_simp
    ring
  change Rect (fun x => m⁻¹ * (D * ((u x * m - approx n (scale 0) u x) / D) +
    ((1/8:ℝ)^2)⁻¹ * piece (rho n) (1/8) u x)) o _ at r
  simp_rw [he] at r
  exact r

end Poisson
open Annuli

/-- Theorem 1.2 with the analytic inputs to Lemma 2.1 and weak Harnack
specified explicitly. The conclusion controls the actual Fréchet
gradient on the entire unit ball. -/
theorem lipschitz_unit_ball {n : ℕ} (o : ComplexModel n) {α K m L I U H : ℝ}
    (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L) (hU : 0 ≤ U) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u g : ComplexModel n → ℝ, Continuous u →
      (∀ z ∈ ball o 2, |u z| ≤ U) →
      GradientBound u (ball o 2) α K → RootMeanData o g (1/4) m L I →
      (∀ p ∈ ball o (3/2), GreenLaws 0 (zoom p (1/4) u) (pull p (1/4) g)) →
      (∀ t, 0 < t → t ≤ 1/8 → ∀ x ∈ ball o 1, WeakHarnack (normalized u t) x H) →
      GradientBound u (ball o 1) 1 C := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨M,hM,h⟩ := quadratic_small_scales o hn hα hα1 hK hm hL
    (rootUpper n (1/4) L I) (show (0:ℝ) < 1/4 by norm_num)
  obtain ⟨C,hC,hr⟩ := Poisson.rect_from_harnack o hM.le hH hU
  refine ⟨C,hC,?_⟩
  intro u g hu hb grad root laws hh
  have hscaled : ∀ p ∈ ball o (2-2*(1/4)), GreenLaws 0 (zoom p (1/4) u) (pull p (1/4) g) :=
    by norm_num; exact laws
  have hv (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1/8) (z : ComplexModel n) (hz : z ∈ ball o (3/2)) :
      0 ≤ normalized u t z ∧ normalized u t z ≤ M := by
    have hz' : z ∈ ball o (2-2*(1/4)) := by norm_num; exact hz
    obtain ⟨hl,hu'⟩ := h u g grad (root.toBall (by norm_num) hm) hscaled t ht
      (by linarith) z hz'
    exact ⟨div_nonneg hl (sq_nonneg t), (div_le_iff₀ (by positivity : 0 < t^2)).mpr hu'⟩
  have hd (z : ComplexModel n) (hz : z ∈ ball o 1) :=
    grad.diff z (ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) hz)
  refine ⟨hd,?_⟩
  intro x hx y hy
  rw [Real.rpow_one]
  exact (hr u hu hb hv hh).gradient hC hd _ hx _ hy

end InteriorCMA
