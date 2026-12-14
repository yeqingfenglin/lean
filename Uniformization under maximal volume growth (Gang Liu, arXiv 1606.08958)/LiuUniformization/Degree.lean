import LiuUniformization.Order

/-! # Nonconstant functions have degree at least one -/

noncomputable section
set_option autoImplicit false

open Filter Real
open scoped Topology
namespace KahlerRigidity.Liu
open KahlerRigidity.CheegerColding

variable {X : Type*} [MetricSpace X] [ProperSpace X]
  {A : Subalgebra ℂ (X → ℂ)} {p : X} {f : X → ℂ}

/-- The signed interior gradient estimate excludes all sublinear orders.
No assertion about the dimension or regularity of a tangent cone is needed. -/
theorem degree_ge_one (hl : UniformGradient A) (ht : ThreeCircle p A)
    (hf : f ∈ A) (hc : Continuous f) (he : (exponents p f).Nonempty)
    (hn : ∃ x, f x ≠ f p) : 1 ≤ sInf (exponents p f) := by
  obtain ⟨x,hx⟩ := hn
  have hne : f ≠ 0 := by rintro rfl; exact hx rfl
  let d := sInf (exponents p f)
  by_contra! h
  have hd : d < 1 := h
  obtain ⟨B,hB,hg⟩ := hl
  have hlim : Tendsto (fun R : ℝ =>
      (B * maxModulus p f 1 * 2^d * dist p x) * R^(d-1)) atTop (𝓝 0) := by
    simpa only [neg_sub,mul_zero] using (tendsto_rpow_neg_atTop (sub_pos.mpr hd)).const_mul
      (B * maxModulus p f 1 * 2^d * dist p x)
  apply (dist_pos.mpr hx).not_ge
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (dist p x)] with R hR hr
  have hr' := one_pos.trans_le hR
  have h2 : 0 < 2*R := by positivity
  have hu : maxModulus p f (2*R) ≤ maxModulus p f 1 * (2*R)^d := by
    have hh := ratio_antitone_degree ht hf hc hne he (one_pos : (0:ℝ) < 1) h2 (by linarith)
    change maxModulus p f (2*R) / (2*R)^d ≤ maxModulus p f 1 / (1:ℝ)^d at hh
    rw [Real.one_rpow,div_one,div_le_iff₀ (rpow_pos_of_pos h2 _)] at hh
    exact hh
  refine (hg p f hf R _ hr' (maxModulus_pos ht hf hc hne h2)
    (maxModulus_spec p hc h2).2 x p hr (by simpa using hr'.le)).trans ?_
  rw [dist_comm x p]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hB.le)
    (by positivity : 0 ≤ dist p x / R)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr'.le, Real.rpow_sub hr',Real.rpow_one]
  ring

end KahlerRigidity.Liu


