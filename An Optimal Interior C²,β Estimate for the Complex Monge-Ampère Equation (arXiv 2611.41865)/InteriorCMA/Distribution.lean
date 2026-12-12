import InteriorCMA.TestFunctions
import InteriorCMA.Taylor
import InteriorCMA.Symmetry
import InteriorCMA.DensityMean

/-!
# The distributional estimate at the end of Section 4.1
-/

open MeasureTheory Metric Set Laplacian Filter
open scoped Topology
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace InteriorCMA
variable {n : ℕ} {o : ComplexModel n} {u : ComplexModel n → ℝ}

/-- A nonnegative quadratic error bound implies both inequalities
for the distributional real Laplacian, with the exact factor 8(n+1). -/
theorem laplacian_of_green_error (hu : Continuous u) {C : ℝ}
    (he : ∀ t : ℝ, 0 < t → t ≤ 1/2 → ∀ z ∈ ball o 1,
      0 ≤ green u t z - u z ∧ green u t z - u z ≤ C*t^2)
    {f : ComplexModel n → ℝ} (hf : ContDiff ℝ 2 f)
    (hs : Function.support f ⊆ ball o 1) (hp : ∀ z, 0 ≤ f z) :
    0 ≤ (∫ z, u z * Δ f z) ∧ (∫ z, u z * Δ f z) ≤ 8*((n:ℝ)+1)*C*∫ z, f z := by
  have hc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall o 1)
    (hs.trans ball_subset_closedBall)
  have h := distributional_of_test_limit hu hf hs hp he
    (fun _ ht => integral_green_quotient_symm hf.continuous hc hu ht) (tendsto_green_second hf)
  have hd : Module.finrank ℝ (ComplexModel n) = 2*n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
    simp [ComplexModel]
  rw [hd, Nat.cast_mul, Nat.cast_ofNat,
    show 4 * (2 * (n:ℝ) + 2) = 8 * ((n:ℝ) + 1) by ring] at h
  exact h

/-- Distributional convergence of the rescaled errors on arbitrary
compactly supported tests in the ball, without a sign condition. -/
theorem green_quotient_distribution (hu : Continuous u)
    {f : ComplexModel n → ℝ} (hf : ContDiff ℝ 2 f) (hs : Function.support f ⊆ ball o 1) :
    Tendsto (fun t : ℝ => ∫ z, f z * ((green u t z - u z) / t^2))
      (𝓝[>] 0) (𝓝 ((∫ z, u z * Δ f z) / (8*((n:ℝ)+1)))) := by
  have hc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall o 1)
    (hs.trans ball_subset_closedBall)
  have h := tendsto_test_integrals hu hf hs (tendsto_green_second_complex hf)
  rw [← integral_div]
  simp_rw [mul_div_assoc]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (integral_green_quotient_symm hf.continuous hc hu ht).symm

/-- Interior Laplacian bound of Section 4.1, with the root density
controlled by its integral and its corrected submean inequality. The
constant is uniform over the potentials, densities and test functions. -/
theorem interior_laplacian (o : ComplexModel n) {α K m L I : ℝ}
    (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ u g : ComplexModel n → ℝ, Continuous u →
      GradientBound u (ball o 2) α K → RootMeanData o g (1/2) m L I →
      (∀ p ∈ ball o 1, GreenLaws 0 (zoom p (1/2) u) (pull p (1/2) g)) →
      (∀ p ∈ ball o 1, ∀ s ∈ Ioo (0:ℝ) (1/2), u p ≤ ballMean u s p) →
      (∀ t, 0 < t → t ≤ 1/2 → ∀ p ∈ ball o 1,
        0 ≤ green u t p - u p ∧ green u t p - u p ≤ C*t^2) ∧
      ∀ f : ComplexModel n → ℝ, ContDiff ℝ 2 f → Function.support f ⊆ ball o 1 →
        (∀ p, 0 ≤ f p) → 0 ≤ (∫ z, u z * Δ f z) ∧
          (∫ z, u z * Δ f z) ≤ 8*((n:ℝ)+1)*C*∫ z, f z := by
  obtain ⟨C,hC,h⟩ := quadratic_unit_ball o hn hα hα1 hK hm hL (rootUpper n (1/2) L I)
  refine ⟨C,hC,?_⟩
  intro u g hu hg hroot hl hs
  have he := h u g hu hg (hroot.toBall (by norm_num) hm) hl hs
  exact ⟨he, fun _ hf hsupp hp => laplacian_of_green_error hu he hf hsupp hp⟩

end InteriorCMA
