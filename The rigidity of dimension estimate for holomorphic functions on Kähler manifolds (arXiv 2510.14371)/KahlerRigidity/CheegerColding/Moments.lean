import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Passing a weighted gradient pairing to zero scale

The pairing is complex bilinear. The covariance of the kernel converts
the weighted product of the first-order terms to a multiple of the
coordinate pairing, without complex conjugation.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open MeasureTheory Metric

variable {k : ℕ} {χ : EuclideanSpace ℝ (Fin k) → ℝ}

/-- A continuous family with common compact cutoff has a continuous integral. -/
theorem continuous_kernel_integral (hc : Continuous χ) (hs : tsupport χ ⊆ closedBall 0 1)
    (F : ℝ → EuclideanSpace ℝ (Fin k) → ℂ) (hF : Continuous (Function.uncurry F)) :
    Continuous (fun r => ∫ t, χ t • F r t) := by
  let K := closedBall (0 : EuclideanSpace ℝ (Fin k)) 1
  let A := fun (r : ℝ) (t : EuclideanSpace ℝ (Fin k)) => χ t • F r t
  have hA : Continuous (Function.uncurry A) := (hc.comp continuous_snd).smul hF
  have heq (r : ℝ) : (∫ t in K, A r t) = ∫ t, χ t • F r t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have hz : χ t = 0 := by
      by_contra ht'
      exact ht (hs (subset_closure ht'))
    simp [A, hz]
  simp_rw [← heq]
  exact continuous_parametric_integral_of_continuous hA (isCompact_closedBall _ _)

private theorem moment_integrable (hc : Continuous χ) (hs : tsupport χ ⊆ closedBall 0 1)
    (j l : Fin k) : Integrable (fun t => χ t • ((t j : ℂ) * (t l : ℂ))) := by
  apply Continuous.integrable_of_hasCompactSupport
  · apply hc.smul
    fun_prop
  · apply HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)
    intro t ht
    have hz : χ t = 0 := by
      by_contra ht'
      exact ht (hs (subset_closure ht'))
    rw [hz, zero_smul]

/-- Compute the integral of two linear forms from the second moments. -/
theorem integral_linear_pairing (hc : Continuous χ) (hs : tsupport χ ⊆ closedBall 0 1)
    {c : ℂ} (hm : ∀ j l : Fin k,
      (∫ t, χ t • ((t j : ℂ) * (t l : ℂ))) = if j = l then c else 0)
    (v w : Fin k → ℂ) :
    (∫ t, χ t • ((∑ j, (t j : ℂ) * v j) * (∑ l, (t l : ℂ) * w l))) =
      c * ∑ j, v j * w j := by
  let A := fun (j l : Fin k) (t : EuclideanSpace ℝ (Fin k)) =>
    (χ t • ((t j : ℂ) * (t l : ℂ))) * (v j * w l)
  have hint (j l : Fin k) : Integrable (A j l) :=
    (moment_integrable hc hs j l).mul_const (v j * w l)
  have it (j l : Fin k) : (∫ t, A j l t) = (if j = l then c else 0) * (v j * w l) := by
    unfold A
    rw [integral_mul_const, hm]
  have expansion (t : EuclideanSpace ℝ (Fin k)) :
      χ t • ((∑ j, (t j : ℂ) * v j) * (∑ l, (t l : ℂ) * w l)) = ∑ j, ∑ l, A j l t := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    unfold A
    rw [smul_mul_assoc, mul_mul_mul_comm]
  simp_rw [expansion]
  rw [integral_finsetSum _ (f := fun j t => ∑ l, A j l t)
    (fun j _ => integrable_finsetSum _ fun l _ => hint j l), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (f := A j) (fun l _ => hint j l)]
  simp [it, ite_mul]

/-- Vanishing of the weighted bilinear pairing at positive scales implies
isotropy of the two vectors of first derivatives. -/
theorem kernel_gradient_pairing (hc : Continuous χ) (hs : tsupport χ ⊆ closedBall 0 1)
    {c : ℂ} (hn : c ≠ 0) (hm : ∀ j l : Fin k,
      (∫ t, χ t • ((t j : ℂ) * (t l : ℂ))) = if j = l then c else 0)
    (v w : Fin k → ℂ) (H G : ℝ → EuclideanSpace ℝ (Fin k) → ℂ)
    (hH : Continuous (Function.uncurry H)) (hG : Continuous (Function.uncurry G))
    (h₀ : ∀ t, H 0 t = ∑ j, (t j : ℂ) * v j)
    (g₀ : ∀ t, G 0 t = ∑ j, (t j : ℂ) * w j)
    (he : ∀ r : ℝ, 0 < r → (∫ t, χ t • (H r t * G r t)) = 0) :
    ∑ j, v j * w j = 0 := by
  have hc' := continuous_kernel_integral hc hs (fun r t => H r t * G r t) (hH.mul hG)
  have heq : Set.EqOn (fun r => ∫ t, χ t • (H r t * G r t)) (fun _ => 0) (Set.Ioi 0) :=
    fun r hr => he r hr
  have hzero : (∫ t, χ t • (H 0 t * G 0 t)) = 0 :=
    heq.closure hc' continuous_const (show (0 : ℝ) ∈ closure (Set.Ioi 0) by simp)
  simp_rw [h₀, g₀] at hzero
  rw [integral_linear_pairing hc hs hm] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left hn

private theorem radial_integral_isometry
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → χ x = χ y)
    (e : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
    (F : EuclideanSpace ℝ (Fin k) → ℝ) :
    (∫ t, χ t * F (e t)) = ∫ t, χ t * F t := by
  have hmeas : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have h := e.measurePreserving.integral_comp hmeas (fun t => χ t * F t)
  have he (t) : χ (e t) = χ t := hrad _ _ (e.norm_map t)
  simp only [he] at h
  exact h

private theorem off_diagonal_moment (hrad : ∀ x y, ‖x‖ = ‖y‖ → χ x = χ y)
    {j l : Fin k} (hjl : j ≠ l) :
    (∫ t, χ t * (t j * t l)) = 0 := by
  let flip : Fin k → (ℝ ≃ₗᵢ[ℝ] ℝ) := fun i =>
    if i = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  let e : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
    LinearIsometryEquiv.piLpCongrRight 2 flip
  have hj (t : EuclideanSpace ℝ (Fin k)) : e t j = -t j := by
    change flip j (t j) = _
    simp [flip]
  have hl (t : EuclideanSpace ℝ (Fin k)) : e t l = t l := by
    change flip l (t l) = _
    simp [flip, Ne.symm hjl]
  have h := radial_integral_isometry hrad e (fun t => t j * t l)
  simp only [hj, hl, neg_mul, mul_neg, integral_neg] at h
  exact CharZero.neg_eq_self_iff.mp h

private theorem diagonal_moment_eq (hrad : ∀ x y, ‖x‖ = ‖y‖ → χ x = χ y)
    (i j : Fin k) : (∫ t, χ t * (t j * t j)) = ∫ t, χ t * (t i * t i) := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have he (t : EuclideanSpace ℝ (Fin k)) : e t i = t j := by
    change t ((Equiv.swap i j).symm i) = _
    simp
  have h := radial_integral_isometry hrad e (fun t => t i * t i)
  simp only [he] at h
  exact h

private theorem diagonal_moment_pos (hc : Continuous χ) (hs : tsupport χ ⊆ closedBall 0 1)
    (hpos : 0 < χ 0) (hNN : ∀ t, 0 ≤ χ t) (i : Fin k) :
    0 < ∫ t, χ t * (t i * t i) := by
  let F := fun t => χ t * (t i * t i)
  have hF : Continuous F := by unfold F; fun_prop
  have hsF : HasCompactSupport F := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)
    intro t ht
    have hz : χ t = 0 := by
      by_contra ht'
      exact ht (hs (subset_closure ht'))
    unfold F
    rw [hz, zero_mul]
  have hnonneg : 0 ≤ F := fun t => mul_nonneg (hNN _) (mul_self_nonneg _)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_lt continuous_const hc) 0 (show 0 < χ 0 from hpos)
  let t := EuclideanSpace.single i (ε / 2)
  have ht : 0 < χ t := hball (by
    rw [mem_ball, dist_zero_right]
    simpa [t, Real.norm_of_nonneg (half_pos hε).le] using half_lt_self hε)
  have hti : t i = ε / 2 := by simp [t]
  apply hF.integral_pos_of_hasCompactSupport_nonneg_nonzero hsF hnonneg (x := t)
  unfold F
  rw [hti]
  exact (mul_pos ht (mul_pos (half_pos hε) (half_pos hε))).ne'

/-- Sign changes kill off-diagonal moments, and coordinate permutations
identify the diagonal ones. A kernel positive at the origin and nonnegative
elsewhere gives a nonzero common moment. Dimension zero is vacuous. -/
theorem radial_covariance (hc : Continuous χ) (hs : tsupport χ ⊆ closedBall 0 1)
    (hpos : 0 < χ 0) (hNN : ∀ t, 0 ≤ χ t) (hrad : ∀ x y, ‖x‖ = ‖y‖ → χ x = χ y) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ j l : Fin k,
      (∫ t, χ t • ((t j : ℂ) * (t l : ℂ))) = if j = l then c else 0 := by
  by_cases hk : Nonempty (Fin k)
  · obtain ⟨i⟩ := hk
    refine ⟨↑(∫ t, χ t * (t i * t i)),
      Complex.ofReal_ne_zero.mpr (diagonal_moment_pos hc hs hpos hNN i).ne', ?_⟩
    intro j l
    simp only [Complex.real_smul, ← Complex.ofReal_mul, integral_complex_ofReal]
    by_cases hjl : j = l
    · subst l
      rw [if_pos rfl, diagonal_moment_eq hrad i j]
    · rw [if_neg hjl, off_diagonal_moment hrad hjl, Complex.ofReal_zero]
  · exact ⟨1, one_ne_zero, fun j => (hk ⟨j⟩).elim⟩

end KahlerRigidity.CheegerColding
