import InteriorCMA.Sphere
import InteriorCMA.DensityMean

/-!
# From monotone ball averages to the spherical upper comparison

A thin shell at the outer boundary has mean at least the outer ball
mean. The Haar polar decomposition then compares that ball mean with
the average on the boundary sphere.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace InteriorCMA
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {x : E} {s t : ℝ} {u : E → ℝ}

theorem polar_nonpos (hi : Integrable u volume)
    (hh : ∀ r : ℝ, 0 < r → (∫ w : sphere (0:E) 1, u (r • (w:E))
      ∂(volume : Measure E).toSphere) ≤ 0) : (∫ y, u y) ≤ 0 := by
  let T := homeomorphUnitSphereProd E
  let G (z : sphere (0:E) 1 × Ioi (0:ℝ)) := u ((T.symm z : E))
  have hp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have h : Integrable G ((volume : Measure E).toSphere.prod
      (Measure.volumeIoiPow (Module.finrank ℝ E-1))) := by
    rw [← hp.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
    have hc : IntegrableOn u ({0}ᶜ : Set E) volume := hi.integrableOn
    rw [integrableOn_iff_comap_subtypeVal (by measurability)] at hc
    simpa only [G,T,Function.comp_def,Homeomorph.symm_apply_apply] using hc
  have he := hp.integral_comp (Homeomorph.measurableEmbedding _) G
  have eq : (∫ y, u y) = ∫ z, G z ∂(volume : Measure E).toSphere.prod
      (Measure.volumeIoiPow (Module.finrank ℝ E-1)) := by
    rw [← he]
    simp only [G,T,Homeomorph.symm_apply_apply]
    rw [integral_subtype_comap (measurableSet_singleton _).compl u,restrict_compl_singleton]
  rw [eq,integral_prod_symm G h]
  apply integral_nonpos
  intro r
  exact hh r.1 r.property

private def pair (u : E → ℝ) (x y : E) := (u (x+y)+u (x-y))/2

omit [Nontrivial E] in
private theorem pair_integral (hu : Continuous u) (x : E) (c : ℝ) (hs : 0 < s) :
    (∫ y in closedBall (0:E) s, pair u x y - c) =
      volume.real (closedBall (0:E) s) * (ballMean u s x - c) := by
  let B := closedBall (0:E) s
  have hneg : (∫ y in B, u (x-y)) = ∫ y in B, u (x+y) := by
    let R := LinearIsometryEquiv.neg ℝ (E := E)
    have h := R.measurePreserving.setIntegral_preimage_emb
      R.toMeasurableEquiv.measurableEmbedding (fun y => u (x+y)) B
    have he : R ⁻¹' B = B := by ext y; simp [B, mem_closedBall]
    rw [he] at h
    simpa [R,sub_eq_add_neg] using h
  have hplus : (∫ y in B, u (x+y)) = ∫ y in closedBall x s, u y := by
    have h := (measurePreserving_add_left volume x).setIntegral_preimage_emb
      (MeasurableEquiv.addLeft x).measurableEmbedding u (closedBall x s)
    have he : (fun y => x+y) ⁻¹' closedBall x s = B := by
      ext y
      simp [B,mem_closedBall,dist_eq_norm]
    rw [he] at h
    exact h
  have hi : IntegrableOn (fun y => u (x+y)) B volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
  have hj : IntegrableOn (fun y => u (x-y)) B volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
  have hk : IntegrableOn (pair u x) B volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by unfold pair; fun_prop)
  have hp : 0 < volume.real (closedBall (0:E) s) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ hs).ne' measure_closedBall_lt_top.ne
  have he : volume.real (closedBall x s) = volume.real (closedBall (0:E) s) := by
    rw [Measure.addHaar_real_closedBall _ _ hs.le,Measure.addHaar_real_closedBall _ _ hs.le]
  rw [integral_sub hk (integrableOn_const measure_closedBall_lt_top.ne),setIntegral_const,
    ballMean_eq_setAverage _ _ hs,setAverage_eq,smul_eq_mul,smul_eq_mul,he,
    mul_sub,mul_inv_cancel_left₀ hp.ne']
  unfold pair
  rw [integral_div,integral_add hi hj,hneg,hplus]
  ring

omit [Nontrivial E] in
theorem sphere_mean_continuous (hu : Continuous u) (x : E) :
    Continuous (fun r => sphereMean u r x) := by
  let F (r : ℝ) (w : sphere (0:E) 1) := pair u x (r • (w:E))
  have hf : Continuous F.uncurry := by unfold Function.uncurry F pair; fun_prop
  have hh := continuous_parametric_integral_of_continuous
    (μ := (volume : Measure E).toSphere) hf isCompact_univ
  simp only [setIntegral_univ] at hh
  simp only [sphereMean,average_eq,smul_eq_mul]
  exact continuous_const.mul hh

theorem ball_le_sphere (hu : Continuous u) (x : E) (ht : 0 < t)
    (hm : ∀ r : ℝ, 0 < r → r ≤ t → ballMean u r x ≤ ballMean u t x) :
    ballMean u t x ≤ sphereMean u t x := by
  by_contra! h
  obtain ⟨c,hc,hc'⟩ := exists_between h
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp
    ((sphere_mean_continuous hu x).continuousAt.eventually (gt_mem_nhds hc))
  let a := max (t/2) (t-δ/2)
  have ha : 0 < a := (half_pos ht).trans_le (le_max_left _ _)
  have hat : a < t := max_lt (by linarith) (by linarith)
  have hinside (r : ℝ) (hr : r ∈ Ioc a t) : sphereMean u r x < c := by
    apply hb
    rw [mem_ball,Real.dist_eq,abs_lt]
    have h1 : t-δ/2 ≤ a := le_max_right _ _
    constructor <;> linarith [hr.1,hr.2]
  let S := closedBall (0:E) t \ closedBall 0 a
  let f (y : E) := pair u x y - c
  have hS : MeasurableSet S := measurableSet_closedBall.diff measurableSet_closedBall
  have hi : IntegrableOn f (closedBall 0 t) volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by unfold f pair; fun_prop)
  have hh : (∫ y in S, f y) ≤ 0 := by
    rw [← integral_indicator hS]
    apply polar_nonpos ((hi.mono_set sdiff_subset).integrable_indicator hS)
    intro r hr
    have he (w : sphere (0:E) 1) : r • (w:E) ∈ S ↔ r ∈ Ioc a t := by
      simp [S,mem_closedBall,norm_smul,Real.norm_of_nonneg hr.le,
        mem_sphere_zero_iff_norm.mp w.property,and_comm]
    by_cases hm' : r ∈ Ioc a t
    · have he' : (fun w : sphere (0:E) 1 => S.indicator f (r • (w:E))) =
          fun w : sphere (0:E) 1 => f (r • (w:E)) :=
        funext fun w => indicator_of_mem ((he w).mpr hm') f
      rw [he']
      have hu' := hinside r hm'
      let μ := (volume : Measure E).toSphere
      have hp : 0 < μ.real univ :=
        ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))
          (measure_ne_top _ _)
      have hh' : Integrable (fun w : sphere (0:E) 1 => pair u x (r • (w:E))) μ :=
        Continuous.integrable_of_hasCompactSupport (by unfold pair; fun_prop)
          (HasCompactSupport.of_compactSpace _)
      change (⨍ w : sphere (0:E) 1, pair u x (r • (w:E)) ∂μ) < c at hu'
      rw [average_eq,smul_eq_mul,inv_mul_lt_iff₀ hp] at hu'
      unfold f
      rw [integral_sub hh' (integrable_const _),integral_const,smul_eq_mul]
      exact sub_nonpos.mpr hu'.le
    · apply integral_nonpos
      intro w
      exact (indicator_of_notMem (mt (he w).mp hm') f).le
  unfold f S at hh
  rw [setIntegral_sdiff measurableSet_closedBall hi (closedBall_subset_closedBall hat.le),
    pair_integral hu x c ht,pair_integral hu x c ha] at hh
  have hvol : volume.real (closedBall (0:E) a) < volume.real (closedBall (0:E) t) := by
    rw [Measure.addHaar_real_closedBall _ _ ha.le,Measure.addHaar_real_closedBall _ _ ht.le]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hat ha.le Module.finrank_pos.ne')
      (ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne)
  have hupper := mul_le_mul_of_nonneg_left (sub_le_sub (hm a ha hat.le) (le_refl c))
    (show 0 ≤ volume.real (closedBall (0:E) a) from measureReal_nonneg)
  have hstrict := mul_lt_mul_of_pos_right hvol (sub_pos.mpr hc')
  linarith

end InteriorCMA
