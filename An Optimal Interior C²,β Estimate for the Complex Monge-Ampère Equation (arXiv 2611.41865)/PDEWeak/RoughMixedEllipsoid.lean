import PDEWeak.RoughMixedDual
import PDEWeak.RoughMixedPair
import PDEWeak.SphereTests

/-!
# Distributional limit of the mixed ellipsoid difference

The antipodal mean is symmetric under Lebesgue integration. Move the
difference to the smooth test, then apply the radial flux formula only to
that test. A fixed compact enlargement controls all the translated
supports, without any global growth bound on the potential.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Filter Metric Set Laplacian MeasureTheory InteriorCMA InteriorCMA.Regularity
open scoped ContDiff ComplexOrder Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
noncomputable section
namespace PDEWeak.RoughMixed
variable {n : ℕ} {u φ : ComplexModel n → ℝ} {M : Herm n} {t : ℝ}
local notation "X" => ComplexModel n
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)

private theorem continuous_mean (hu : Continuous u) (A : X ≃L[ℝ] X) (t : ℝ) :
    Continuous (fun z => sphereMean (fun x => u (z + A x)) t 0) := by
  let F (z : X) (y : S) := (u (z + A (0 + t • (y:X))) + u (z + A (0 - t • (y:X)))) / 2
  have hF : Continuous F.uncurry := by unfold F Function.uncurry; fun_prop
  have hc := continuous_parametric_integral_of_continuous (μ := σ) hF isCompact_univ
  rw [Measure.restrict_univ] at hc
  simp only [sphereMean,average_eq,smul_eq_mul]
  exact continuous_const.mul hc

/-- A fixed ellipsoid difference can be paired with any continuous compact test. -/
theorem ellipsoid_integrable (hu : Continuous u) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (A : X ≃L[ℝ] X) (t : ℝ) :
    Integrable (fun z => ((sphereMean (fun x => u (z + A x)) t 0 - u z)/t^2) * φ z) volume :=
  ((((continuous_mean hu A t).sub hu).div_const _).mul hφ).integrable_of_hasCompactSupport hc.mul_left

private theorem shift_outside {z y : X} (A : X ≃L[ℝ] X)
    (hz : z ∉ cthickening ‖A.toContinuousLinearMap‖ (tsupport φ)) (hy : ‖y‖ ≤ 1) :
    z + A y ∉ tsupport φ := by
  intro h
  apply hz
  apply closedBall_subset_cthickening h
  rw [mem_closedBall,dist_comm,dist_eq_norm,add_sub_cancel_left]
  exact (A.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hy)

private theorem shift_zero {z y : X} (A : X ≃L[ℝ] X)
    (hz : z ∉ cthickening ‖A.toContinuousLinearMap‖ (tsupport φ)) (hy : ‖y‖ ≤ 1) :
    φ (z + A y) = 0 :=
  image_eq_zero_of_notMem_tsupport (shift_outside A hz hy)

private theorem mean_repr (hu : Continuous u) (hφ : Continuous φ)
    (hc : HasCompactSupport φ ∨ HasCompactSupport u) (A : X ≃L[ℝ] X) (ht : t ∈ Ioo 0 1) :
    (∫ z, sphereMean (fun x => u (z + A x)) t 0 * φ z) =
      ((σ).real univ)⁻¹ * ∫ y : S, ∫ z,
        ((u (z + A (t • (y:X))) + u (z + -A (t • (y:X)))) / 2) * φ z ∂volume ∂σ := by
  let F (z : X) (y : S) := ((u (z + A (t • (y:X))) + u (z + -A (t • (y:X)))) / 2) * φ z
  have hF : Continuous F.uncurry := by unfold F Function.uncurry; fun_prop
  have hcompact : HasCompactSupport F.uncurry := by
    rcases hc with hc | hc
    · apply HasCompactSupport.intro (hc.prod isCompact_univ)
      rintro ⟨z,y⟩ hz
      have h : z ∉ tsupport φ := fun h => hz ⟨h,mem_univ _⟩
      simp [Function.uncurry,F,image_eq_zero_of_notMem_tsupport h]
    apply HasCompactSupport.intro
      ((hc.cthickening (r := ‖A.toContinuousLinearMap‖)).prod isCompact_univ)
    rintro ⟨z,y⟩ hz
    have h : z ∉ cthickening ‖A.toContinuousLinearMap‖ (tsupport u) :=
      fun h => hz ⟨h,mem_univ _⟩
    have hy : ‖t • (y:X)‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg ht.1.le,mem_sphere_zero_iff_norm.mp y.property,mul_one]
      exact ht.2.le
    have hn := shift_zero A h (y := -(t • (y:X))) (by rwa [norm_neg])
    rw [map_neg] at hn
    simp only [Function.uncurry,F,shift_zero A h hy,hn,add_zero,zero_div,zero_mul]
  have hi : Integrable F.uncurry (volume.prod σ) :=
    hF.integrable_of_hasCompactSupport hcompact
  rw [← integral_integral_swap hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [sphereMean,average_eq,smul_eq_mul,F,zero_add,zero_sub,map_neg,
    integral_mul_const,mul_assoc]

private theorem translation_pair (hu : Continuous u) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (d : X) :
    (∫ z, ((u (z + d) + u (z + -d)) / 2) * φ z) =
      ∫ z, ((φ (z + d) + φ (z + -d)) / 2) * u z := by
  have hi (a : X) : Integrable (fun z => u (z + a) * φ z) volume :=
    ((hu.comp (continuous_id.add continuous_const)).mul hφ).integrable_of_hasCompactSupport
      hc.mul_left
  have hj (a : X) : Integrable (fun z => φ (z + a) * u z) volume :=
    ((hφ.comp (continuous_id.add continuous_const)).mul hu).integrable_of_hasCompactSupport
      (hc.comp_homeomorph (Homeomorph.addRight a)).mul_right
  have he (a : X) : (∫ z, u (z + a) * φ z) = ∫ z, φ (z + -a) * u z := by
    rw [← integral_add_right_eq_self (μ := volume) (fun z => φ (z + -a) * u z) a]
    simp only [add_neg_cancel_right,mul_comm]
  simp only [div_mul_eq_mul_div,add_mul,integral_div]
  rw [integral_add (hi d) (hi (-d)),integral_add (hj d) (hj (-d)),he,he,neg_neg,add_comm]

private theorem quotient_symm (hu : Continuous u) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (A : X ≃L[ℝ] X) (ht : t ∈ Ioo 0 1) :
    (∫ z, ((sphereMean (fun x => u (z + A x)) t 0 - u z)/t^2) * φ z) =
      ∫ z, ((sphereMean (fun x => φ (z + A x)) t 0 - φ z)/t^2) * u z := by
  have hm : (∫ z, sphereMean (fun x => u (z + A x)) t 0 * φ z) =
      ∫ z, sphereMean (fun x => φ (z + A x)) t 0 * u z := by
    rw [mean_repr hu hφ (Or.inl hc) A ht,mean_repr hφ hu (Or.inr hc) A ht]
    exact congrArg (_ * ·) (integral_congr_ae (Eventually.of_forall fun _ =>
      translation_pair hu hφ hc _))
  have hi : Integrable (fun z => sphereMean (fun x => u (z + A x)) t 0 * φ z) volume :=
    ((continuous_mean hu A t).mul hφ).integrable_of_hasCompactSupport hc.mul_left
  have hj : Integrable (fun z => φ z * u z) volume :=
    (hφ.mul hu).integrable_of_hasCompactSupport hc.mul_right
  have hk : Integrable (fun z => sphereMean (fun x => φ (z + A x)) t 0 * u z) volume := by
    apply ((continuous_mean hφ A t).mul hu).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (hc.cthickening (r := ‖A.toContinuousLinearMap‖))
    intro z hz
    have h (y : S) : ‖t • (y:X)‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg ht.1.le,mem_sphere_zero_iff_norm.mp y.property,mul_one]
      exact ht.2.le
    have hn (y : S) : ‖-(t • (y:X))‖ ≤ 1 := by rw [norm_neg]; exact h y
    simp only [Pi.mul_apply,sphereMean,zero_add,zero_sub,shift_zero A hz (h _),
      shift_zero A hz (hn _),add_zero,zero_div,average_eq,integral_zero,smul_zero,zero_mul]
  simp only [div_mul_eq_mul_div,integral_div,sub_mul,mul_comm (u _) (φ _)]
  rw [integral_sub hi hj,integral_sub hk hj,hm]

private theorem quotient_green [NeZero n] {v : X → ℝ} (hv : ContDiff ℝ 2 v) (ht : 0 < t) :
    (sphereMean v t 0 - v 0) / t^2 = green (Δ v) t 0 / (4 * (n:ℝ)) := by
  have hd : Module.finrank ℝ X = 2*n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex]
    simp [ComplexModel]
  rw [SphereDerivative.integrate (fun _ hf => flux_average hf) hv
    (Flux.laplacian_continuous hv) ht 0,hd,green]
  push_cast
  ring

/-- The ellipsoid difference converges to the mixed trace in distributions.
The change of variables is used only on the smooth test function. -/
theorem ellipsoid_limit [NeZero n] (hu : Continuous u) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hM : M.PosDef) (A : X ≃L[ℝ] X)
    (hA : ∀ (v : X → ℝ) (p y : X), ContDiffAt ℝ 2 v (p + A y) →
      Δ (fun x => v (p + A x)) y = 4 * (M * complexHessian v (p + A y)).trace.re) :
    Tendsto (fun t => ∫ z, ((sphereMean (fun x => u (z + A x)) t 0 - u z)/t^2) * φ z)
      (𝓝[>] (0:ℝ)) (𝓝 ((∫ z, u z * (M * complexHessian φ z).trace.re)/(n:ℝ))) := by
  let T (z : X) := (M * complexHessian φ z).trace.re
  let v (z y : X) := φ (z + A y)
  let Q (t : ℝ) (z : X) := (sphereMean (v z) t 0 - φ z)/t^2
  have h₂ := contDiff_infty.mp hφ 2
  have hv (z : X) : ContDiff ℝ 2 (v z) :=
    h₂.comp (contDiff_const.add A.toContinuousLinearMap.contDiff)
  have he (z y : X) : Δ (v z) y = 4 * T (z + A y) := hA φ z y h₂.contDiffAt
  have hq (t : ℝ) (ht : 0 < t) (z : X) : Q t z = green (Δ (v z)) t 0 / (4 * (n:ℝ)) := by
    have h := quotient_green (hv z) ht
    rwa [show v z 0 = φ z by simp [v]] at h
  have htst := trace_test hM hφ
  have htc : HasCompactSupport T := hc.of_isClosed_subset isClosed_closure htst.2
  obtain ⟨C,hC⟩ := htc.exists_bound_of_continuous htst.1
  let K := cthickening ‖A.toContinuousLinearMap‖ (tsupport φ)
  have hK : IsCompact K := hc.cthickening
  let B (z : X) := 4 * C / (4 * (n:ℝ)) * ‖u z‖
  have hB : Integrable (K.indicator B) volume :=
    (integrable_indicator_iff hK.measurableSet).mpr
      ((continuous_const.mul hu.norm).continuousOn.integrableOn_compact hK)
  rw [← integral_div]
  suffices hl : Tendsto (fun t => ∫ z, Q t z * u z) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z, u z * T z / (n:ℝ))) by
    apply hl.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    exact (quotient_symm hu hφ.continuous hc A ht).symm
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hB ?_
  · filter_upwards with t
    exact ((((continuous_mean hφ.continuous A t).sub hφ.continuous).div_const
      (t^2)).mul hu).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    filter_upwards with z
    have hΔ := Flux.laplacian_continuous (hv z)
    rw [norm_mul,hq t ht.1,← G_real hΔ ht.1.le,norm_div,
      Real.norm_of_nonneg (show 0 ≤ 4 * (n:ℝ) by positivity)]
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply LLZPrepare.G_norm hΔ ht.1
      intro y _
      rw [he,norm_mul,Real.norm_of_nonneg (show (0:ℝ) ≤ 4 by norm_num)]
      exact mul_le_mul_of_nonneg_left (hC _) (by norm_num)
    rw [indicator_of_notMem hz]
    have hz' : ‖G (Δ (v z)) t 0‖ ≤ 0 := by
      apply LLZPrepare.G_norm hΔ ht.1
      intro y hy
      have hnot : z + A y ∉ tsupport φ :=
        shift_outside A hz ((mem_closedBall_zero_iff.mp hy).trans ht.2.le)
      rw [he,show T (z + A y) = 0 from image_eq_zero_of_notMem_tsupport (mt (@htst.2 _) hnot),
        mul_zero,norm_zero]
    rw [le_antisymm hz' (norm_nonneg _),zero_div,zero_mul]
  · filter_upwards with z
    have h := ((green_pointwise (Flux.laplacian_continuous (hv z)) 0).div_const
      (4 * (n:ℝ))).mul_const (u z)
    rw [he,map_zero,add_zero,show 4 * T z / (4 * (n:ℝ)) * u z = u z * T z / (n:ℝ)
      by ring] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hq t ht]

end PDEWeak.RoughMixed
