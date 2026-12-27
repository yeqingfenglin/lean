import InteriorCMA.Distributional

/-!
# Section 4 with the original density and all three C¹,¹ bounds

Recover the integrability of the density root from f ∈ L¹. The mean
bound determines its integral, and the constructed representative has
nth power f almost everywhere. The gradient size follows from the
original Hölder seminorm and the potential bound.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Metric Set MeasureTheory PshLines
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace InteriorCMA
open Annuli Density

variable {n : ℕ} {o : ComplexModel n} {u f : ComplexModel n → ℝ} {α K m M L U H : ℝ}

def root (f : ComplexModel n → ℝ) (x : ComplexModel n) : ℝ := f x ^ (n:ℝ)⁻¹

theorem density_root_data [NeZero n] (hf : IntegrableOn f (ball o 2) volume)
    (hf0 : ∀ᵐ x ∂volume.restrict (ball o 2), 0 ≤ f x)
    (hfloor : ∀ᵐ x ∂volume.restrict (ball o 2), m ≤ root f x)
    (hL : 0 ≤ L) (hl : Lower o (root f) L) :
    Data o (root f) m L ∧
      (∀ᵐ x ∂volume.restrict (ball o 2), representative o (root f) L x ^ n = f x) := by
  let _ : IsFiniteMeasure (volume.restrict (ball o 2)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (NeZero.pos n)
  have hi : IntegrableOn (root f) (ball o 2) volume := by
    have h := integrable_norm_rpow_of_le hf.1 (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹)
      zero_le_one (inv_le_one_of_one_le₀ hn) (by simpa using hf.norm)
    apply h.congr
    filter_upwards [hf0] with x hx
    rw [Real.norm_of_nonneg hx]
    rfl
  have hd : Data o (root f) m L := ⟨hi,hfloor,hL,hl⟩
  refine ⟨hd,?_⟩
  filter_upwards [hd.ae_eq,hf0] with x he hx
  rw [he]
  exact Real.rpow_inv_natCast_pow hx (NeZero.ne n)

theorem GradientBound.interior_norm (h : GradientBound u (ball o 2) α K)
    (hα : 0 ≤ α) (hK : 0 ≤ K) (hU : 0 ≤ U)
    (hb : ∀ z ∈ ball o 2, |u z| ≤ U) {x : ComplexModel n} (hx : x ∈ ball o 1) :
    ‖fderiv ℝ u x‖ ≤ K + 2*U := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have hs : closedBall x 1 ⊆ ball o 2 := by
    intro y hy
    exact mem_ball.mpr (by linarith [mem_closedBall.mp hy,mem_ball.mp hx,dist_triangle y x o])
  have hx' := hs (mem_closedBall_self zero_le_one)
  have hv' : x + v ∈ closedBall x 1 := by simp [mem_closedBall,dist_eq_norm,hv]
  have hl (y : ComplexModel n) (hy : y ∈ closedBall x 1) :
      ‖fderiv ℝ u y - fderiv ℝ u x‖ ≤ K := by
    refine (h.holder _ hx' _ (hs hy)).trans ?_
    exact mul_le_of_le_one_right hK (Real.rpow_le_one dist_nonneg (mem_closedBall.mp hy) hα)
  have ht := (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => h.diff z (hs hz)) hl (mem_closedBall_self zero_le_one) hv'
  rw [add_sub_cancel_left, hv, mul_one, Real.norm_eq_abs] at ht
  rw [Real.norm_eq_abs]
  obtain ⟨h1,h2⟩ := abs_le.mp ht
  obtain ⟨h3,h4⟩ := abs_le.mp (hb _ hx')
  obtain ⟨h5,h6⟩ := abs_le.mp (hb _ (hs hv'))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Conditional Theorem 1.2. The constant is chosen before u and f.
The only extra PDE inputs are those in ChartInput and (4.17). -/
theorem interior_c11 (o : ComplexModel n)
    (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L) (hU : 0 ≤ U) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ u f : ComplexModel n → ℝ, Continuous u →
      PlurisubharmonicOn (fun z => (u z : EReal)) (ball o 2) →
      (∀ z ∈ ball o 2, |u z| ≤ U) → GradientBound u (ball o 2) α K →
      IntegrableOn f (ball o 2) volume → (∀ᵐ x ∂volume.restrict (ball o 2), 0 ≤ f x) →
      (∀ᵐ x ∂volume.restrict (ball o 2), m ≤ root f x) → Lower o (root f) L →
      (⨍ x in ball o 2, root f x) ≤ M →
      (∀ p ∈ ball o (3/2), ChartInput 0 (zoom p (1/4) u)
        (pull p (1/4) (representative o (root f) L))) →
      (∀ t, 0 < t → t ≤ 1/8 → ∀ x ∈ ball o 1, WeakHarnack (normalized u t) x H) →
      (∀ z ∈ ball o 1, |u z| + ‖fderiv ℝ u z‖ ≤ C) ∧ GradientBound u (ball o 1) 1 C := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨D,hD,h⟩ := lipschitz_from_distribution o (I := volume.real (ball o 2) * M)
    hn hα hα1 hK hm hL hU hH
  refine ⟨D+K+3*U,by positivity,?_⟩
  intro u f hu hp hb grad hf hf0 hfloor hl hav hin hh
  have hm' : 0 < volume.real (ball o 2) := ENNReal.toReal_pos
    (measure_ball_pos volume o (by norm_num : (0:ℝ)<2)).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hm'] at hav
  have hc := h u _ hu hp hb grad (density_root_data hf hf0 hfloor hL hl).1 hav hin hh
  refine ⟨?_,hc.diff,?_⟩
  · intro z hz
    have hz' := grad.interior_norm (alpha_positive hn hα).le hK.le hU hb hz
    linarith [hb z (ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) hz)]
  intro x hx y hy
  exact (hc.holder x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith)
    (Real.rpow_nonneg dist_nonneg _))

/-- The high exponent in Section 3 with the Hölder bound imposed directly
on f. Uniformity in the lower and upper density bounds is explicit. -/
theorem holder_from_density (o : ComplexModel n) {β : ℝ}
    (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hK : 0 < K) (hm : 0 < m) (M : ℝ)
    (hL : 0 ≤ L) :
    ∃ η D : ℝ, 1-β/((n:ℝ)*(2+β)-1) < η ∧ η ≤ 1 ∧ 0 < D ∧
      ∀ u f : ComplexModel n → ℝ, Continuous u →
      PlurisubharmonicOn (fun z => (u z : EReal)) (ball o 2) →
      GradientBound u (ball o 2) α K →
      Continuous f → (∀ z ∈ ball o 2, m ≤ f z ∧ f z ≤ M) →
      (∀ x ∈ ball o 2, ∀ y ∈ ball o 2, |f x - f y| ≤ L * dist y x ^ β) →
      (∀ p ∈ ball o 1, ∀ j,
        ChartInput 0 (zoom p (radius j/2) u) (pull p (radius j/2) (root f))) →
      GradientBound u (ball o 1) η D := by
  have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have he := (inv_pos.mpr hpos).le
  obtain ⟨η,D,hη,hη1,hD,h⟩ := holder_from_psh o hn hα hα1 hβ hβ1 hK
    (Real.rpow_pos_of_pos hm (n:ℝ)⁻¹) (M ^ (n:ℝ)⁻¹) hL
  refine ⟨η,D,hη,hη1,hD,?_⟩
  intro u f hu hs grad hf hv hβf hin
  have h0 (x : ComplexModel n) (hx : x ∈ ball o 2) := hm.le.trans (hv x hx).1
  have hpow (x : ComplexModel n) (hx : x ∈ ball o 2) : root f x ^ n = f x :=
    Real.rpow_inv_natCast_pow (h0 x hx) (by omega)
  refine h u (root f) hu hs grad (hf.rpow_const (fun _ => Or.inr he)) ?_ ?_ hin
  · exact fun z hz => ⟨Real.rpow_le_rpow hm.le (hv _ hz).1 he,
      Real.rpow_le_rpow (h0 _ hz) (hv _ hz).2 he⟩
  intro x hx y hy
  rw [hpow _ hx,hpow _ hy]
  exact (le_abs_self _).trans (hβf x hx y hy)

end InteriorCMA
