import KahlerRigidity.ExampleFamily

/-!
# Distinguishing the examples by their intrinsic geometry

If 0 < a < b < 1, the image of the first coordinate line under a
holomorphic isometry from the a-metric to the b-metric would have
sublinear growth in all complex coordinates. Cauchy's inequality makes
its derivative vanish, contradicting the existence of a holomorphic
inverse. No assumption on the image of the origin is needed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

open PoincareMT Filter
open scoped Manifold Bundle Topology ContDiff ENNReal

namespace KahlerRigidity.ExampleMetric.ProductGeometry

variable {n : ℕ} {σ : Type*} [Fintype σ]
    (e : RealModel n ≃L[ℝ] (Option σ → ℂ)) {a b : ℝ}

private theorem weighted_norm_bound (hb : 0 < b) (hb' : b < 1) (w : Option σ → ℂ) :
    ‖w‖ ^ b ≤ radius b w := by
  rw [← Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (radius_pos ..).le hb]
  refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (radius_pos ..).le _)).mpr ?_
  intro i
  cases i with
  | none =>
    exact (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (radius_pos ..).le hb).mpr
      (first_le_radius ..)
  | some i =>
    have h : ‖w (some i)‖ ≤ radius b w :=
      (norm_le_pi_norm (fun j => w (some j)) i).trans (tail_le_radius ..)
    refine h.trans ?_
    simpa using Real.rpow_le_rpow_of_exponent_le (radius_one_le b w)
      (one_le_inv₀ hb |>.mpr hb'.le)

private theorem vanishing_derivative {F : ℂ → Option σ → ℂ}
    (hF : Differentiable ℂ F) (hb : 0 < b) (hab : a < b) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖F z‖ ^ b ≤ C * ‖z‖ ^ a) :
    deriv F 0 = 0 := by
  by_contra h
  have hp : 0 < ‖deriv F 0‖ ^ b := Real.rpow_pos_of_pos (norm_pos_iff.mpr h) _
  obtain ⟨R,hR,hR'⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((tendsto_rpow_atTop (sub_pos.mpr hab)).eventually
      (eventually_gt_atTop (C / ‖deriv F 0‖ ^ b)))).exists
  have hr := zero_lt_one.trans_le hR
  have hc : ‖deriv F 0‖ ≤ (C * R ^ a) ^ b⁻¹ / R := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hF.diffContOnCl
    intro z hz
    have hz' : ‖z‖ = R := by simpa [Metric.mem_sphere] using hz
    rw [Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (by positivity) hb,← hz']
    exact hbound z (hz'.symm ▸ hR)
  have hle := (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hb).mp
    ((le_div_iff₀ hr).mp hc)
  rw [Real.mul_rpow (norm_nonneg _) hr.le] at hle
  have hu : C < ‖deriv F 0‖ ^ b * R ^ (b-a) := (div_lt_iff₀' hp).mp hR'
  rw [Real.rpow_sub hr,← mul_div_assoc] at hu
  exact hu.not_ge ((div_le_iff₀ (by positivity)).mpr hle)

private theorem source_upper (ha : 0 < a) (ha' : a < 1) (z : ℂ) :
    ((metric e a).edist 0 (firstLine e z)).toReal ≤ ‖z‖ ^ a / a := by
  rw [edist_eq_pathDist,map_zero,ENNReal.toReal_ofReal (pathDist_nonneg ..)]
  have h : splitCoordinates e (firstLine e z) = (z,0) := by
    change (e (firstLine e z) none,WithLp.toLp 2 (fun j => e (firstLine e z) (some j))) = _
    simp only [firstLine_none,firstLine_some]
    rfl
  rw [h,le_div_iff₀' ha]
  exact (radial_estimate ha ha' z).2

private theorem first_line_estimate (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) (H : RealModel n → RealModel n)
    (hd : ∀ x y, (metric e b).edist (H x) (H y) = (metric e a).edist x y) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 ≤ ‖z‖ →
      ‖e (H (firstLine e z))‖ ^ b ≤ C * ‖z‖ ^ a := by
  obtain ⟨K,hK,h⟩ := distance_comparison (σ := σ) hb hb'
  let A := ((metric e b).edist 0 (H 0)).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  refine ⟨K * (1 + A + 1 / a),by positivity,fun z hz => ?_⟩
  refine (weighted_norm_bound hb hb' _).trans ((h _).2.trans ?_)
  rw [← origin_distance e b, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK.le
  have ht := (metric e b).toReal_edist_triangle 0 (H 0) (H (firstLine e z))
  rw [hd] at ht
  have h₁ := source_upper e ha ha' z
  have h₂ := mul_le_mul_of_nonneg_left (Real.one_le_rpow hz ha.le)
    (show 0 ≤ 1+A by positivity)
  unfold A at h₂ ⊢
  rw [div_eq_mul_inv] at h₁ ⊢
  linarith only [ht,h₁,h₂]


local notation "Iσ" => 𝓘(ℂ, Fin (Fintype.card σ + 1) → ℂ)

private theorem parameter_ge (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) (H : RealModel n ≃ RealModel n)
    (hd : ∀ x y, (metric e b).edist (H x) (H y) = (metric e a).edist x y) :
    letI := complexAtlas e
    MDifferentiable Iσ Iσ H → MDifferentiable Iσ Iσ H.symm → b ≤ a := by
  let _ := complexAtlas e
  intro hH hI
  by_contra! hab
  let F := fun z => e (H (firstLine e z))
  let G := fun w => e (H.symm (e.symm w)) none
  have hF : Differentiable ℂ F := by
    have h : Differentiable ℂ (e ∘ firstLine e) := by
      refine differentiable_pi.mpr fun i => ?_
      cases i with
      | none => simpa only [Function.comp_apply,firstLine_none] using
          (show Differentiable ℂ (fun z : ℂ => z) from differentiable_id)
      | some i => simpa only [Function.comp_apply,firstLine_some] using
          (show Differentiable ℂ (fun _ : ℂ => (0 : ℂ)) from differentiable_const _)
    have hc := (chart_forward e).comp (hH.comp (chart_inverse e))
    have ht := (mdifferentiable_iff_differentiable.mp hc).comp h
    simpa only [F,Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using ht
  have hG : Differentiable ℂ G := by
    have hc := (chart_forward e).comp (hI.comp (chart_inverse e))
    exact (differentiable_apply none).comp (mdifferentiable_iff_differentiable.mp hc)
  obtain ⟨C,hC,hbound⟩ := first_line_estimate e ha ha' hb hb' H hd
  have h₀ := vanishing_derivative hF hb hab hC hbound
  have hGF : G ∘ F = id := by
    funext z
    simp only [G,F,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply,
      Equiv.symm_apply_apply,firstLine_none,id_eq]
  have ht := (hG (F 0)).hasFDerivAt.comp_hasDerivAt 0 (hF 0).hasDerivAt
  rw [hGF,h₀,map_zero] at ht
  exact zero_ne_one (ht.unique (hasDerivAt_id _))

/-- Two examples from Section 5 are biholomorphically isometric only
if their parameters agree, even allowing arbitrary movement of the
basepoint by the isometry. -/
theorem parameter_eq_of_biholomorphic_isometry (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) (H : RealModel n ≃ RealModel n)
    (hd : ∀ x y, (metric e b).edist (H x) (H y) = (metric e a).edist x y) :
    letI := complexAtlas e
    MDifferentiable Iσ Iσ H → MDifferentiable Iσ Iσ H.symm → a = b := by
  let _ := complexAtlas e
  intro hH hI
  have hd' : ∀ x y, (metric e a).edist (H.symm x) (H.symm y) = (metric e b).edist x y := by
    intro x y
    rw [← hd,H.apply_symm_apply,H.apply_symm_apply]
  exact le_antisymm (parameter_ge e hb hb' ha ha' H.symm hd' hI hH)
    (parameter_ge e ha ha' hb hb' H hd hH hI)

end KahlerRigidity.ExampleMetric.ProductGeometry
