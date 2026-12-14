import KahlerRigidity.Second
import KahlerRigidity.ThreeCircle

/-!
# Growth and degree under rescaling

Three-circle comparison propagates a fixed normalization on a rescaled
unit ball, with constants independent of the scale. A finite-dimensional
interpolation argument on real points then bounds the degree of any
polynomial limit, even when all of the limit variables are real.
-/

noncomputable section
namespace KahlerRigidity

open MvPolynomial Filter
open scoped Topology

variable {X σ : Type*} [MetricSpace X] {A : Subalgebra ℂ (X → ℂ)}
  {p : X} {d : ℕ} {f : X → ℂ} {r M : ℝ}

/-- Polynomial growth rules out a slope strictly larger than d in the
three-circle comparison, at any radius. -/
theorem ThreeCircle.rescale (h : ThreeCircle p A) (hf : f ∈ growthSpace A p d)
    (hr : 0 < r) (hM : 0 < M) (hn : ∀ x, dist p x ≤ r → ‖f x‖ ≤ M)
    {x : X} {R : ℝ} (hR : 1 ≤ R) (hx : dist p x ≤ r * R) :
    ‖f x‖ ≤ M * R^d := by
  rcases le_total (dist p x) r with hle|hle
  · exact (hn _ hle).trans (le_mul_of_one_le_right hM.le (one_le_pow₀ hR))
  have hR₀ := zero_lt_one.trans_le hR
  obtain ⟨ht,C,hC,hglobal⟩ := HasGrowth.mem_exponents (mem_growthSpace.mp hf).2
  have htend : Tendsto (fun b : ℝ => M * R ^ b) (𝓝[>] (d : ℝ)) (𝓝 (M * R ^ d)) := by
    have hc : Continuous (fun b : ℝ => M * R ^ b) :=
      continuous_const.mul (continuous_const.rpow continuous_id (fun _ => .inl hR₀.ne'))
    simpa using (hc.tendsto (d : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (d : ℝ)))
  apply ge_of_tendsto htend
  filter_upwards [self_mem_nhdsWithin] with b hb
  change (d : ℝ) < b at hb
  let a := M / r ^ b
  have ha : 0 < a := by unfold a; positivity
  have hlarge : Tendsto (fun S : ℝ => (C * 2 ^ (d : ℝ)) * S ^ ((d : ℝ) - b)) atTop (𝓝 0) := by
    simpa [neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr hb)).const_mul (C * 2 ^ (d : ℝ))
  obtain ⟨S,hS,hxS,hSb⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((eventually_gt_atTop (dist p x)).and (hlarge.eventually (gt_mem_nhds ha)))).exists
  have hS' := zero_lt_one.trans_le hS
  have hinner (y : X) (hy : dist p y = r) : ‖f y‖ ≤ a * r ^ b := by
    rw [show a = M / r ^ b from rfl, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr b).ne']
    exact hn y hy.le
  have houter (y : X) (hy : dist p y = S) : ‖f y‖ ≤ a * S ^ b := by
    refine (hglobal y).trans ?_
    rw [hy]
    calc
      _ ≤ C * (2 * S) ^ (d : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) ht) hC
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hS'.le, ← mul_assoc]
        rw [Real.rpow_sub hS', ← mul_div_assoc] at hSb
        exact ((div_lt_iff₀ (Real.rpow_pos_of_pos hS' b)).mp hSb).le
  refine (h _ hf.1 a b r S ha hr (hle.trans_lt hxS) hinner houter x hle hxS.le).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg hx (ht.trans hb.le)) ha.le).trans_eq ?_
  rw [Real.mul_rpow hr.le hR₀.le, ← mul_assoc]
  unfold a
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr b).ne']

/-- Coefficient extraction using only evaluation at real points. -/
private theorem coeff_mem_of_real_eval_mem [Finite σ] (U : Submodule ℂ (ℝ → ℂ))
    (P : ℝ → MvPolynomial σ ℂ) (hd : ∀ t, (P t).totalDegree ≤ d)
    (he : ∀ z : σ → ℂ, (∀ i, (z i).im = 0) → (fun t => eval z (P t)) ∈ U)
    (a : σ →₀ ℕ) : (fun t => coeff a (P t)) ∈ U := by
  let B := restrictTotalDegree σ ℂ d
  let Q (t : ℝ) : B := ⟨P t, (mem_restrictTotalDegree _ _ _).mpr (hd t)⟩
  let Z := {z : σ → ℂ // ∀ i, (z i).im = 0}
  let L (z : Z) : B →ₗ[ℂ] ℂ := (aeval z.val).toLinearMap.comp B.subtype
  let K : B →ₗ[ℂ] ℂ := (lcoeff ℂ a).comp B.subtype
  have hK : K ∈ Submodule.span ℂ (Set.range L) := by
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro f hf
    have hz : f.val = 0 := by
      apply eq_of_eval_real
      intro z hz
      rw [map_zero]
      exact ((Submodule.mem_iInf _).mp hf ⟨z,hz⟩ : L ⟨z,hz⟩ f = 0)
    exact show coeff a f.val = 0 by rw [hz, coeff_zero]
  change (fun t => K (Q t)) ∈ U
  clear_value K
  induction hK using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨z,rfl⟩ := hf
    exact he z.val z.property
  | zero => exact U.zero_mem
  | add f g _ _ hf hg => exact U.add_mem hf hg
  | smul c f _ hf => exact U.smul_mem c hf

variable [Fintype σ]

theorem degree_of_mixed_growth {s : Finset σ} {P : MvPolynomial σ ℂ} (hM : 0 ≤ M)
    (h : ∀ z ∈ mixedDomain s, ‖eval z P‖ ≤ M * (2 + ‖z‖)^d) : P.totalDegree ≤ d := by
  let R (t : ℝ) := 1 + dist (0:ℝ) t
  have hR (t : ℝ) : 1 ≤ R t := by simp [R]
  have hpos (t : ℝ) := zero_lt_one.trans_le (hR t)
  let Q (t : ℝ) := dilate (R t) P
  have hQ (t : ℝ) : (Q t).totalDegree ≤ P.totalDegree := degree_dilate _ _
  have he (z : σ → ℂ) (hz : ∀ i, (z i).im = 0) :
      (fun t => eval z (Q t)) ∈ growth (0:ℝ) d := by
    refine ⟨M * (2 + ‖z‖)^d,by positivity,fun t => ?_⟩
    dsimp only [Q]
    rw [eval_dilate]
    have hm : (R t : ℂ) • z ∈ mixedDomain s := by
      intro i _
      simp [hz]
    refine (h _ hm).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos _), mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have := hpos t; positivity) ?_ d) hM
    change 2 + R t * ‖z‖ ≤ (2 + ‖z‖) * R t
    nlinarith [hR t]
  rw [totalDegree, Finset.sup_le_iff]
  intro a ha
  change weight a ≤ d
  by_contra! hdeg
  obtain ⟨N,hN,hb⟩ := coeff_mem_of_real_eval_mem (growth (0:ℝ) d) Q hQ he a
  have hc := norm_pos_iff.mpr (mem_support_iff.mp ha)
  obtain ⟨t,ht⟩ := exists_gt (N / ‖coeff a P‖)
  have ht' : N < R t * ‖coeff a P‖ := by
    apply (div_lt_iff₀ hc).mp
    refine ht.trans ?_
    unfold R
    rw [dist_zero_left, Real.norm_eq_abs]
    linarith [le_abs_self t]
  have h₁ := hb t
  dsimp only [Q] at h₁
  rw [coeff_dilate,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hpos t)] at h₁
  apply h₁.not_gt
  change N * R t ^ d < _
  calc
    _ < R t * ‖coeff a P‖ * R t ^ d :=
      mul_lt_mul_of_pos_right ht' (pow_pos (hpos t) _)
    _ = ‖coeff a P‖ * R t ^ (d+1) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hR t) hdeg) hc.le

/-- Normalization on the original balls suffices for the degree bound on the
limit. Only eventual, pointwise control of the comparison maps is needed. -/
theorem degree_of_normalized_limit {s : Finset σ} {u : ℕ → (σ → ℂ) → X}
    {g : ℕ → X → ℂ} {P : MvPolynomial σ ℂ} {radii : ℕ → ℝ}
    (h : ThreeCircle p A) (hg : ∀ i, g i ∈ growthSpace A p d)
    (hr : ∀ i, 0 < radii i)
    (hu : ∀ z ∈ mixedDomain s, ∀ᶠ i in atTop, dist p (u i z) ≤ radii i * (2 + ‖z‖))
    (hM : 0 < M) (hn : ∀ i y, dist p y ≤ radii i → ‖g i y‖ ≤ M)
    (ha : Approximates s u g P) : P.totalDegree ≤ d := by
  apply degree_of_mixed_growth (s := s) hM.le
  intro z hz
  apply le_of_tendsto (TendstoLocallyUniformlyOn.tendsto_at ha hz).norm
  filter_upwards [hu z hz] with i hi
  exact h.rescale (hg i) (hr i) hM (hn i) (by linarith [norm_nonneg z]) hi

end KahlerRigidity
