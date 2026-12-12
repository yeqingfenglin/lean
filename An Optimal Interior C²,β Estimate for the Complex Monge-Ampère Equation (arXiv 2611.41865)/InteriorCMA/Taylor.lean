import InteriorCMA.Green
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The second-order coefficient of the Green average

Lebesgue measure on the unit ball has isotropic second moment. Its trace
is computed in polar coordinates. This fixes the Laplacian normalization
before integrating over the one-dimensional radial parameter.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Laplacian
open scoped Topology RealInnerProductSpace InnerProductSpace
namespace InteriorCMA

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem norm_second_moment [Nontrivial E] :
    (∫ y in closedBall (0:E) 1, ‖y‖^2) =
      Module.finrank ℝ E * volume.real (closedBall (0:E) 1) /
        ((Module.finrank ℝ E : ℝ) + 2) := by
  let d := Module.finrank ℝ E
  have hd : 0 < d := Module.finrank_pos
  let f := (Iic (1:ℝ)).indicator (fun r => r^2)
  have h₁ : (fun y : E => f ‖y‖) = (closedBall (0:E) 1).indicator (fun y => ‖y‖^2) := by
    ext y
    simp [f, indicator, mem_closedBall]
  have h₂ : (fun r : ℝ => r ^ (d-1) • f r) = (Iic 1).indicator (fun r => r^(d+1)) := by
    ext r
    by_cases hr : r ≤ 1
    · simp only [f, indicator_of_mem (mem_Iic.mpr hr), smul_eq_mul, ← pow_add,
        show d - 1 + 2 = d + 1 by omega]
    · simp [f, indicator, hr]
  have h := integral_fun_norm_addHaar (volume : Measure E) f
  rw [h₁, integral_indicator measurableSet_closedBall, h₂, setIntegral_indicator measurableSet_Iic,
    Ioi_inter_Iic, ← intervalIntegral.integral_of_le (zero_le_one' ℝ), integral_pow] at h
  rw [Measure.addHaar_real_closedBall_eq_addHaar_real_ball]
  simpa [d, nsmul_eq_mul, smul_eq_mul, div_eq_mul_inv, add_assoc, mul_assoc, one_add_one_eq_two] using h

private theorem unit_integral_isometry (R : E ≃ₗᵢ[ℝ] E) (g : E → ℝ) :
    (∫ y in closedBall (0:E) 1, g (R y)) = ∫ y in closedBall (0:E) 1, g y := by
  have h := R.measurePreserving.setIntegral_preimage_emb
    R.toMeasurableEquiv.measurableEmbedding g (closedBall (0:E) 1)
  have he : R ⁻¹' closedBall (0:E) 1 = closedBall (0:E) 1 := by
    ext y
    simp [mem_closedBall]
  rw [he] at h
  exact h

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)

private theorem coord_second_moment (i : ι) :
    (∫ y in closedBall (0:E) 1, ⟪b i, y⟫ ^ 2) =
      volume.real (closedBall (0:E) 1) / ((Module.finrank ℝ E : ℝ) + 2) := by
  have hcard : Module.finrank ℝ E = Fintype.card ι := Module.finrank_eq_card_basis b.toBasis
  have : Nonempty ι := ⟨i⟩
  have hd : 0 < Module.finrank ℝ E := by rw [hcard]; exact Fintype.card_pos
  have : Nontrivial E := Module.finrank_pos_iff.mp hd
  have he (j : ι) : (∫ y in closedBall (0:E) 1, ⟪b j,y⟫^2) =
      ∫ y in closedBall (0:E) 1, ⟪b i,y⟫^2 := by
    let R := Submodule.reflection (ℝ ∙ (b i - b j))ᗮ
    have hR : R (b i) = b j := Submodule.reflection_sub (by simp)
    have hr := unit_integral_isometry R (fun y => ⟪b j,y⟫^2)
    simpa only [← hR, R.inner_map_map] using hr.symm
  have h := norm_second_moment (E := E)
  simp_rw [← b.sum_sq_inner_right] at h
  rw [integral_finsetSum] at h
  · simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hcard] at h
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne' : (Module.finrank ℝ E : ℝ) ≠ 0)
    rwa [← mul_div_assoc]
  · intro j _
    exact ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)

private theorem coord_mixed_moment {i j : ι} (hne : i ≠ j) :
    (∫ y in closedBall (0:E) 1, ⟪b i,y⟫ * ⟪b j,y⟫) = 0 := by
  let R := Submodule.reflection (ℝ ∙ b i)ᗮ
  have hi : R (b i) = -b i := Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  have hj : R (b j) = b j := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact b.orthonormal.2 hne.symm
  have h₁ (y : E) : ⟪b i,R y⟫ = -⟪b i,y⟫ := by
    have h := R.inner_map_map (b i) y
    rw [hi, inner_neg_left] at h
    exact neg_eq_iff_eq_neg.mp h
  have h₂ (y : E) : ⟪b j,R y⟫ = ⟪b j,y⟫ := by
    simpa only [hj] using R.inner_map_map (b j) y
  have h := unit_integral_isometry R (fun y => ⟪b i,y⟫ * ⟪b j,y⟫)
  simp only [h₁, h₂, neg_mul, integral_neg] at h
  linarith

/-- Mean of an arbitrary real bilinear form evaluated on the diagonal of
the unit ball. The form need not be symmetric. -/
theorem ball_quadratic_average (Q : E →L[ℝ] E →L[ℝ] ℝ) :
    (⨍ y in closedBall (0:E) 1, Q y y) =
      (∑ i, Q (b i) (b i)) / ((Module.finrank ℝ E : ℝ) + 2) := by
  classical
  let B := closedBall (0:E) 1
  let d := (Module.finrank ℝ E : ℝ)
  let F (i j : ι) (y : E) := ⟪b i,y⟫ * ⟪b j,y⟫ * Q (b i) (b j)
  have hQ (y : E) : Q y y = ∑ i, ∑ j, F i j y := by
    calc
      Q y y = Q (∑ i, ⟪b i,y⟫ • b i) (∑ i, ⟪b i,y⟫ • b i) := by
        rw [b.sum_repr']
      _ = _ := by
        simp only [map_sum, map_smul, sum_apply,
          smul_apply, smul_eq_mul, Finset.mul_sum, F, mul_assoc]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hi (i j : ι) : IntegrableOn (F i j) B volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by unfold F; fun_prop)
  have hdiag (i : ι) : (∫ y in B, ∑ j, F i j y) =
      volume.real B / (d+2) * Q (b i) (b i) := by
    rw [integral_finsetSum _ (fun j _ => hi i j), Finset.sum_eq_single i]
    · simp only [F, ← sq, integral_mul_const, coord_second_moment b, d, B]
    · intro j _ hj
      simp only [F, integral_mul_const, B, coord_mixed_moment b hj.symm, zero_mul]
    · simp
  have hp : volume.real B ≠ 0 :=
    (ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
      measure_closedBall_lt_top.ne).ne'
  rw [setAverage_eq, smul_eq_mul]
  rw [show (fun y => Q y y) = (fun y => ∑ i, ∑ j, F i j y) from funext hQ]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [hdiag, ← Finset.mul_sum]
  change (volume.real B)⁻¹ * (volume.real B / (d+2) * _) = _ / (d+2)
  field_simp

variable {u : E → ℝ} {x v : E} {ε t : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem quadratic_remainder (hu : ContDiff ℝ 2 u)
    (hs : ∀ a ∈ Icc (0:ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ u) (x + a • v) - fderiv ℝ (fderiv ℝ u) x‖ ≤ ε) :
    |u (x+v) - u x - fderiv ℝ u x v - fderiv ℝ (fderiv ℝ u) x v v / 2| ≤ ε * ‖v‖^2 := by
  let H := fderiv ℝ (fderiv ℝ u)
  have Hc : Continuous H :=
    (hu.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have ht := map_add_eq_sum_add_integral_iteratedFDeriv (f := u) (x := x) (y := v)
    (n := 1) (fun _ _ => hu.contDiffAt)
  have ht' : u (x+v) = u x + fderiv ℝ u x v +
      ∫ a in (0:ℝ)..1, (1-a) * H (x + a • v) v v := by
    simpa [Finset.sum_range_succ, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply,
      iteratedFDeriv_two_apply, H] using ht
  have hi : IntervalIntegrable (fun a : ℝ => (1-a) * H (x+a • v) v v) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hj : IntervalIntegrable (fun a : ℝ => (1-a) * H x v v) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hj' : (∫ a in (0:ℝ)..1, (1-a) * H x v v) = H x v v / 2 := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub (f := fun _ : ℝ => (1:ℝ)) (g := fun a => a)
        intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]
    ring
  have hmain : u (x+v) - u x - fderiv ℝ u x v - H x v v / 2 =
      ∫ a in (0:ℝ)..1, ((1-a) * H (x + a • v) v v - (1-a) * H x v v) := by
    rw [intervalIntegral.integral_sub hi hj, hj', ht']
    ring
  rw [← Real.norm_eq_abs, hmain]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε * ‖v‖^2) ?_).trans
    (by simp)
  intro a ha
  rw [Set.uIoc_of_le zero_le_one] at ha
  have he := hs a ⟨ha.1.le, ha.2⟩
  let D := H (x + a • v) - H x
  have hv := (D v).le_opNorm v
  have hv' := hv.trans (mul_le_mul_of_nonneg_right
    ((D.le_opNorm v).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))) (norm_nonneg _))
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr ha.2)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ha.1.le)).trans ?_
  rw [sq, ← mul_assoc]
  exact hv'

/-- Quantitative Taylor estimate for the ball mean in terms of an oscillation
bound for the Hessian. -/
theorem ball_second_error (hu : ContDiff ℝ 2 u) (hε : 0 ≤ ε)
    {s : ℝ} (hs : 0 < s)
    (hH : ∀ z ∈ closedBall x s,
      ‖fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x‖ ≤ ε) :
    |ballMean u s x - u x - (s^2 / 2) * ((Δ u) x / ((Module.finrank ℝ E : ℝ) + 2))|
      ≤ ε * s^2 := by
  let A := fderiv ℝ u x
  let Q := fderiv ℝ (fderiv ℝ u) x
  let F (y : E) := u (x+s • y) - A (s • y) - (s^2/2) * Q y y
  let B := closedBall (0:E) 1
  have bound (y : E) (hy : y ∈ B) : |F y - u x| ≤ ε * s^2 := by
    have hsy : ‖s • y‖ ≤ s := by
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      exact mul_le_of_le_one_right hs.le (by simpa [B] using hy)
    have hm (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : x + a • (s • y) ∈ closedBall x s := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans hsy
    have ht := quadratic_remainder (x := x) (v := s • y) hu (fun a ha => hH _ (hm a ha))
    have hq : Q (s • y) (s • y) = s^2 * Q y y := by
      simp only [map_smul, smul_apply, smul_eq_mul]; ring
    change |u (x+s • y) - u x - A (s • y) - Q (s • y) (s • y) / 2| ≤ _ at ht
    have he : F y - u x = u (x+s • y) - u x - A (s • y) - Q (s • y) (s • y) / 2 := by
      unfold F
      rw [hq]
      ring
    rw [he]
    exact ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsy _) hε)
  have hc := hu.continuous
  have hi : IntegrableOn (fun y => u (x+s • y)) B volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
  have hj : IntegrableOn (fun y => A (s • y)) B volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
  have hk : IntegrableOn (fun y => (s^2/2) * Q y y) B volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
  have hd : IntegrableOn (fun y => u (x+s • y) - A (s • y)) B volume := hi.sub hj
  have hF : IntegrableOn F B volume := hd.sub hk
  have hp : volume B ≠ 0 := (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hf : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  obtain ⟨y, hy, hleft⟩ := exists_le_setAverage hp hf hF
  obtain ⟨z, hz, hright⟩ := exists_setAverage_le hp hf hF
  have htrace : (⨍ y in B, Q y y) = (Δ u) x / ((Module.finrank ℝ E : ℝ) + 2) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      ball_quadratic_average (stdOrthonormalBasis ℝ E) Q]
    simp [iteratedFDeriv_two_apply, Q]
  have hm : (⨍ y in B, F y) =
      ballMean u s x - (s^2/2) * ((Δ u) x / ((Module.finrank ℝ E : ℝ) + 2)) := by
    rw [← htrace]
    unfold F ballMean
    rw [setAverage_eq, setAverage_eq, setAverage_eq, integral_sub hd hk,
      integral_sub hi hj, integral_const_mul]
    unfold B
    rw [ball_linear_zero]
    simp only [smul_eq_mul]
    ring
  rw [hm] at hleft hright
  rw [abs_le]
  constructor
  · linarith [(abs_le.mp (bound y hy)).1]
  · linarith [(abs_le.mp (bound z hz)).2]

/-- The quantitative second-order estimate is uniform in x whenever the
oscillation hypothesis holds with a common ε. -/
theorem green_second_error (hu : ContDiff ℝ 2 u) (hε : 0 ≤ ε) (ht : 0 < t)
    (hH : ∀ z ∈ closedBall x t,
      ‖fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x‖ ≤ ε) :
    |(green u t x - u x) / t^2 - (Δ u) x / (4 * ((Module.finrank ℝ E : ℝ) + 2))|
      ≤ ε/2 := by
  let c := (Δ u) x / ((Module.finrank ℝ E : ℝ) + 2)
  have hm (s : ℝ) (hs : s ∈ Ioo 0 t) :
      |ballMean u s x - u x - (s^2/2) * c| ≤ ε * s^2 :=
    ball_second_error hu hε hs.1 fun z hz => hH z (closedBall_subset_closedBall hs.2.le hz)
  have hl := green_quadratic_lower ht (radial_integrable hu.continuous x t)
    (L := ε-c/2) (fun s hs => by linarith [(abs_le.mp (hm s hs)).1])
  have hn (s : ℝ) : ballMean (-u) s x = -ballMean u s x := by
    simp only [ballMean, Pi.neg_apply, setAverage_eq, integral_neg, smul_neg]
  have hu' := green_quadratic_lower ht (radial_integrable hu.continuous.neg x t)
    (L := ε+c/2) (fun s hs => by
      rw [hn, Pi.neg_apply]
      linarith [(abs_le.mp (hm s hs)).2])
  have hneg : green (-u) t x = -green u t x := by
    simp only [green, hn, mul_neg, intervalIntegral.integral_neg]
  rw [hneg, Pi.neg_apply] at hu'
  have heq : (Δ u) x / (4 * ((Module.finrank ℝ E : ℝ) + 2)) = c/4 := by
    exact div_mul_eq_div_div_swap ..
  rw [heq, abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith

/-- The normalized Green average converges to the Euclidean Laplacian
divided by 4(D+2), where D is the real dimension. -/
theorem tendsto_green_second (hu : ContDiff ℝ 2 u) (x : E) :
    Tendsto (fun t : ℝ => (green u t x - u x) / t^2) (𝓝[>] 0)
      (𝓝 ((Δ u) x / (4 * ((Module.finrank ℝ E : ℝ) + 2)))) := by
  have hc : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := (Metric.continuousAt_iff (f := fderiv ℝ (fderiv ℝ u)) (a := x)).mp hc.continuousAt ε hε
  refine ⟨δ, hδ, fun t ht htδ => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (mem_Ioi.mp ht)] at htδ
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply green_second_error hu hε.le ht
  intro z hz
  have h' := (h ((mem_closedBall.mp hz).trans_lt htδ)).le
  exact (dist_eq_norm (fderiv ℝ (fderiv ℝ u) z) (fderiv ℝ (fderiv ℝ u) x)).ge.trans h'

/-- Real dimension 2n gives the coefficient 1/(8(n+1)) on complex space. -/
theorem tendsto_green_second_complex {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℂ (Fin n)) :
    Tendsto (fun t : ℝ => (green f t x - f x) / t^2) (𝓝[>] 0)
      (𝓝 ((Δ f) x / (8 * ((n:ℝ) + 1)))) := by
  have h := tendsto_green_second hf x
  have hd : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2*n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
    simp
  rw [hd, Nat.cast_mul, Nat.cast_ofNat,
    show 4 * (2 * (n:ℝ) + 2) = 8 * ((n:ℝ) + 1) by ring] at h
  exact h


end InteriorCMA
