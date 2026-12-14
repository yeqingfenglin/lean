import KahlerRigidity.CheegerColding.MovingCenter

/-!
# Recentering a linear growth bound

Three-circle comparison propagates a local slope bound at the center
outwards for functions of linear growth. A separate inward comparison
at each new center removes the additive error caused by translation.
-/

noncomputable section
set_option autoImplicit false

namespace KahlerRigidity.CheegerColding

open Filter Metric
open scoped Topology

variable {X : Type*} [MetricSpace X] {A : Subalgebra ℂ (X → ℂ)} {f : X → ℂ}
  {p x : X}

private theorem centered_linear_growth (hf : f ∈ growthSpace A p 1) (x : X) :
    (fun y => f y - f x) ∈ growthSpace A x 1 := by
  rw [growthSpace_center_eq A p x] at hf
  have hconst : (fun _ : X => f x) ∈ growthSpace A x 1 := by
    refine mem_growthSpace.mpr ⟨A.algebraMap_mem (f x), ‖f x‖, norm_nonneg _, fun z => ?_⟩
    rw [pow_one]
    exact le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right dist_nonneg)
  exact Submodule.sub_mem _ hf hconst

private theorem outward_slope (h : ThreeCircle x A) (hf : f ∈ growthSpace A x 1)
    {C : ℝ} (hC : 0 < C) (hlocal : ∀ᶠ z in 𝓝 x, ‖f z‖ ≤ C * dist x z)
    (z : X) : ‖f z‖ ≤ C * dist x z := by
  obtain ⟨r, hr, hl⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hlocal
  have hn (y : X) (hy : dist x y ≤ r) : ‖f y‖ ≤ C * dist x y :=
    hl (mem_closedBall.mpr ((dist_comm _ _).trans_le hy))
  rcases le_total (dist x z) r with hz | hz
  · exact hn _ hz
  have hbound (y : X) (hy : dist x y ≤ r) : ‖f y‖ ≤ C * r :=
    (hn y hy).trans (mul_le_mul_of_nonneg_left hy hC.le)
  have hb := h.rescale hf hr (mul_pos hC hr) hbound (R := dist x z / r)
    ((one_le_div hr).mpr hz) (mul_div_cancel₀ _ hr.ne').symm.le
  rwa [pow_one, mul_assoc, mul_div_cancel₀ _ hr.ne'] at hb

/-- If a function has at least a linear zero, an outer slope bound
controls every interior value. -/
private theorem inward_slope (h : ThreeCircle x A) (hf : f ∈ A)
    {L : ℝ} (hl : ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ L * dist x y)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hbound : ∀ y, dist x y = R → ‖f y‖ ≤ C * R)
    {z : X} (hz : dist x z ≤ R) : ‖f z‖ ≤ C * dist x z := by
  by_cases he : x = z
  · subst z
    simpa using hl.self_of_nhds
  have hx := dist_pos.mpr he
  obtain ⟨δ, hδ, hlocal⟩ := Metric.eventually_nhds_iff.mp hl
  have htend : Tendsto (fun b : ℝ => C * R / R^b * dist x z ^ b) (𝓝[<] 1)
      (𝓝 (C * dist x z)) := by
    have hc : Continuous (fun b : ℝ => C * R / R^b * dist x z ^ b) :=
      (continuous_const.div (continuous_const.rpow continuous_id (fun _ => .inl hR.ne'))
        (fun _ => (Real.rpow_pos_of_pos hR _).ne')).mul
        (continuous_const.rpow continuous_id (fun _ => .inl hx.ne'))
    simpa only [Real.rpow_one, mul_div_cancel_right₀ _ hR.ne'] using
      (hc.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
  apply ge_of_tendsto htend
  filter_upwards [self_mem_nhdsWithin] with b hb
  change b < 1 at hb
  let a := C * R / R ^ b
  have ha : 0 < a := by unfold a; positivity
  have hsmall : Tendsto (fun r : ℝ => L * r ^ (1-b)) (𝓝[>] 0) (𝓝 0) := by
    have hh := Real.continuousAt_rpow_const 0 (1-b) (.inr (sub_nonneg.mpr hb.le))
    simpa [Real.zero_rpow (sub_pos.mpr hb).ne'] using
      (hh.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).const_mul L
  obtain ⟨r,hr,hrδ,hrx,hrb⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hx)).and
    (hsmall.eventually (gt_mem_nhds ha))))).exists
  change 0 < r at hr
  refine h _ hf a b r R ha hr (hrx.trans_le hz) ?_ ?_ z hrx.le hz
  · intro y hy
    have hu := hlocal (y := y) (by rw [dist_comm, hy]; exact hrδ)
    rw [hy] at hu
    rw [Real.rpow_sub hr, Real.rpow_one, ← mul_div_assoc] at hrb
    exact hu.trans ((div_lt_iff₀ (Real.rpow_pos_of_pos hr b)).mp hrb).le
  · intro y hy
    unfold a
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR b).ne']
    exact hbound _ hy

/-- A local Lipschitz bound at one point extends to all pairs for
linear growth functions obeying the three-circle theorem at every point. -/
theorem global_linear_slope (h : ∀ y, ThreeCircle y A) (hf : f ∈ growthSpace A p 1)
    (hl : ∀ y, ∃ L : ℝ, ∀ᶠ z in 𝓝 y, dist (f z) (f y) ≤ L * dist y z)
    {C : ℝ} (hC : 0 < C) (hlocal : ∀ᶠ z in 𝓝 x, dist (f z) (f x) ≤ C * dist x z)
    (y z : X) : dist (f z) (f y) ≤ C * dist y z := by
  have hrad (v : X) : dist (f v) (f x) ≤ C * dist x v := by
    simp only [dist_eq_norm] at hlocal ⊢
    exact outward_slope (h x) (centered_linear_growth hf x) hC hlocal v
  obtain ⟨L,hL⟩ := hl y
  rw [dist_eq_norm]
  simp only [dist_eq_norm] at hL
  have ht : Tendsto (fun c : ℝ => c * dist y z) (𝓝[>] C) (𝓝 (C * dist y z)) :=
    (continuous_id.mul continuous_const).continuousWithinAt.tendsto
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with c hc
  change C < c at hc
  let R := max (1 + dist y z) (2 * C * dist x y / (c - C))
  have hR : 1 + dist y z ≤ R := le_max_left ..
  have hzR := (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)).trans hR
  have hε := (div_le_iff₀ (sub_pos.mpr hc)).mp (show 2 * C * dist x y / (c-C) ≤ R from
    le_max_right ..)
  apply inward_slope (h y) (centered_linear_growth hf y).1 hL (hC.trans hc)
    (show 0 < R from lt_of_lt_of_le (by positivity) hR) _ hzR
  intro w hw
  rw [← dist_eq_norm]
  have htri := dist_triangle x y w
  rw [hw] at htri
  have ht' := dist_triangle (f w) (f x) (f y)
  rw [dist_comm (f x)] at ht'
  linarith only [ht', hrad w, hrad y, hε, mul_le_mul_of_nonneg_left htri hC.le]

end KahlerRigidity.CheegerColding
