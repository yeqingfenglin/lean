import KahlerRigidity.UniformWeightMean
import KahlerRigidity.Growth

/-!
# Weighted L² control implies polynomial growth

The growth exponent obtained by applying the mean value inequality at
the radius 1 + dist p x is smaller by n than half the growth exponent
of the exponential of the weight. The compact term can be handled
separately, before the use of the polynomial bound.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000
open Set Filter Metric MeasureTheory
open scoped Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

open KahlerRigidity.CheegerColding

variable {n : ℕ} {X : Type*} [MetricSpace X] [ProperSpace X]
  {A : Subalgebra ℂ (X → ℂ)}

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ]


def WeightedBound (μ : Measure X) (u : X → ℂ) (φ : X → ℝ) (M : ℝ) : Prop :=
  Integrable (fun z => ‖u z‖^2 * Real.exp (-φ z)) μ ∧
    (∫ z, ‖u z‖^2 * Real.exp (-φ z) ∂μ) ≤ M

theorem WeightedBound.local_mass {φ : X → ℝ} {M N : ℝ} {u : X → ℂ}
    (h : WeightedBound μ u φ M) (hu : Continuous u) (x : X) (R : ℝ)
    (hN : 0 ≤ N) (he : ∀ z ∈ ball x R, Real.exp (φ z) ≤ N) :
    (∫ z in ball x R, ‖u z‖^2 ∂μ) ≤ N*M := by
  let v := fun z => ‖u z‖^2 * Real.exp (-φ z)
  have hv : 0 ≤ᵐ[μ] v := Eventually.of_forall fun z => by unfold v; positivity
  calc
    _ ≤ ∫ z in ball x R, N * v z ∂μ := by
      refine setIntegral_mono_on (integral_on_ball (hu.norm.pow 2) x R)
        ((h.1.const_mul N).integrableOn) measurableSet_ball fun z hz => ?_
      apply le_trans _ (mul_le_mul_of_nonneg_right (he z hz)
        (show 0 ≤ v z by unfold v; positivity))
      unfold v
      rw [Real.exp_neg,mul_left_comm,mul_inv_cancel₀ (Real.exp_pos _).ne',mul_one]
    _ = N * ∫ z in ball x R, v z ∂μ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left ((setIntegral_le_integral h.1 hv).trans h.2) hN

private theorem mass_le {F ψ : X → ℂ} (hF : Continuous F) (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (x : X) (R : ℝ) :
    (∫ z in ball x R, ‖F z‖^2 ∂μ) ≤
      2 * (∫ z in ball x R, ‖(F-ψ) z‖^2 ∂μ) + 2 * ∫ z, ‖ψ z‖^2 ∂μ := by
  have hi : Integrable (fun z => ‖ψ z‖^2) μ := by
    apply (hψ.norm.pow 2).integrable_of_hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact hc (fun z hz => subset_tsupport ψ ?_)
    exact fun he => hz (by simp [he])
  have hj : IntegrableOn (fun z => ‖(F-ψ) z‖^2) (ball x R) μ :=
    integral_on_ball (μ := μ) ((hF.sub hψ).norm.pow 2) x R
  calc
    _ ≤ ∫ z in ball x R, (2 * ‖(F-ψ) z‖^2 + 2 * ‖ψ z‖^2) ∂μ := by
      refine setIntegral_mono_on (integral_on_ball (hF.norm.pow 2) x R)
        ((hj.const_mul _).add (hi.integrableOn.const_mul _)) measurableSet_ball fun z _ => ?_
      have h : ‖F z‖ ≤ ‖(F-ψ) z‖ + ‖ψ z‖ :=
        (by simpa using norm_add_le ((F-ψ) z) (ψ z))
      refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
      nlinarith only [sq_nonneg (‖(F-ψ) z‖ - ‖ψ z‖)]
    _ ≤ _ := by
      rw [integral_add (hj.const_mul _) (hi.integrableOn.const_mul _),
        integral_const_mul,integral_const_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
        (Eventually.of_forall fun _ => sq_nonneg _)) (by norm_num))

theorem polynomial_of_weighted {F ψ : X → ℂ} {φ : X → ℝ} {M N : ℝ} {p : X} {d : ℕ}
    (hm : MeanBound A μ n) (hF : F ∈ A) (hc : Continuous F) (hψ : Continuous ψ)
    (hcomp : HasCompactSupport ψ) (hw : WeightedBound μ (F-ψ) φ M)
    (hM : 0 ≤ M) (hN : 0 < N) (he : ∀ z, Real.exp (φ z) ≤ N * (1+dist p z)^(2*d)) :
    HasGrowth p (d-n) F := by
  obtain ⟨B,hB,h⟩ := hm
  let I := ∫ z, ‖ψ z‖^2 ∂μ
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  let L := B * (2 * (N * (2:ℝ)^(2*d) * M) + 2 * I)
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨Real.sqrt L,Real.sqrt_nonneg _,fun x => ?_⟩
  let R := 1 + dist p x
  have hR : 1 ≤ R := le_add_of_nonneg_right dist_nonneg
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hb := hw.local_mass (hc.sub hψ) x R
    (show 0 ≤ N * (2*R)^(2*d) by positivity) (fun z hz => (he z).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by have hz' := mem_ball.mp hz; unfold R at *; linarith [dist_triangle p x z,
          dist_comm z x]) _) hN.le))
  have ht : R^(2*n) * ‖F x‖^2 ≤ L * R^(2*d) := by
    apply (h F hF x R hR').trans
    unfold L
    rw [mul_assoc B]
    apply mul_le_mul_of_nonneg_left _ hB.le
    apply (mass_le hc hψ hcomp x R).trans
    rw [add_mul]
    apply add_le_add
    · apply (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      rw [mul_pow 2 R]
      ring
    · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR)
  change ‖F x‖ ≤ Real.sqrt L * R^(d-n)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hL,← pow_mul,mul_comm (d-n)]
  apply le_of_mul_le_mul_left _ (pow_pos hR' (2*n))
  apply ht.trans
  rw [mul_left_comm,← pow_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega)) hL

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
