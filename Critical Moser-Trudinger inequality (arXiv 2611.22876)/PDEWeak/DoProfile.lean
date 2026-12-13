import PDEWeak.DoConstruction

/-!
# The uniform limit of the approximants for a mean field solution

Each classical approximant can be compared directly with the weak
shrinking profile. Their difference on the parabolic boundary controls
the difference everywhere. This identifies the limit before taking
any limits of derivatives.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
open Filter Metric Set
open scoped Topology ContDiff
open KEBall.BedfordTaylor
open PshLines.FirstPass (ComplexModel)

namespace PDEWeak

variable {n : ℕ} {Λ : ℝ} {u v : ComplexModel n → ℝ}

/-- A uniform bound for the trace error relative to the weak profile
propagates throughout the closed cylinder. -/
theorem BoundedSolution.profile_contraction (h : BoundedSolution Λ u) (hn : 0 < n)
    (hv : Continuous v) (he : EqOn v u (complexUnitBall n))
    {F : ℝ → ComplexModel n → ℝ} (hf : DoFlow (coefficient Λ u) F) {M : ℝ}
    (hi : ∀ x ∈ closedBall (0 : ComplexModel n) 1, dist (v x) (F 0 x) ≤ M)
    (hl : ∀ t ∈ Icc 0 (1/2 : ℝ), ∀ x ∈ sphere (0 : ComplexModel n) 1,
      dist ((1-t)*v x) (F t x) ≤ M) :
    ∀ t ∈ Icc 0 (1/2 : ℝ), ∀ x ∈ closedBall (0 : ComplexModel n) 1,
      dist ((1-t)*v x) (F t x) ≤ M := by
  let W (t : ℝ) (x : ComplexModel n) := (1-t)*v x
  have hW : ContinuousOn (Function.uncurry W) (doSlab n 0) :=
    ((continuous_const.sub continuous_fst).mul (hv.comp continuous_snd)).continuousOn
  have hspace (t : ℝ) : ContinuousOn (W t) (complexUnitBall n) :=
    (continuous_const.mul hv).continuousOn
  have hd (t : ℝ) (x : ComplexModel n) : HasDerivAt (fun s => W s x) (-v x) t := by
    simpa only [neg_mul, one_mul] using (((hasDerivAt_id' t).const_sub (1:ℝ)).mul_const (v x))
  have hs (t : ℝ) (ht : t ∈ Ioc 0 (1/2:ℝ)) (x : ComplexModel n) (hx : x ∈ ball 0 1) :
      ContDiffAt ℝ 2 (F t) x :=
    ((hf.smooth t ht).contDiffAt (closedBall_mem_nhds_of_mem hx)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hc (t : ℝ) (ht : t ∈ Ioc 0 (1/2:ℝ)) :
      0 < (1-t)^n * coefficient Λ u :=
    mul_pos (pow_pos (by linarith [ht.2]) n) (h.coefficient_pos hn)
  have hi' (x : ComplexModel n) (hx : x ∈ closedBall 0 1) :
      -M ≤ W 0 x - F 0 x ∧ W 0 x - F 0 x ≤ M := by
    simpa only [W, sub_zero, one_mul, Real.dist_eq, abs_le] using hi x hx
  have hl' (t : ℝ) (ht : t ∈ Icc 0 (1/2:ℝ)) (x : ComplexModel n) (hx : x ∈ sphere 0 1) :
      -M ≤ W t x - F t x ∧ W t x - F t x ≤ M := by
    simpa only [Real.dist_eq, abs_le] using hl t ht x hx
  have h₁ : ∀ t ∈ Icc 0 (1/2:ℝ), ∀ x ∈ closedBall (0 : ComplexModel n) 1,
      F t x - W t x - M ≤ 0 := by
    apply parabolic_nonpos (by norm_num : (0:ℝ) < 1/2) (F := fun t x => F t x - W t x - M)
      ((hf.continuous.sub hW).sub continuousOn_const)
      (fun x hx => by linarith only [(hi' x hx).1])
      (fun t ht x hx => by linarith only [(hl' t ht x hx).1])
    intro t ht x hx hm
    have hmax : IsLocalMax (fun z => F t z - W t z) x := by
      filter_upwards [hm] with z hz
      exact (sub_le_sub_iff_right M).mp hz
    obtain ⟨hp,d,hder,heq⟩ := hf.equation t ht x hx
    have hlower := (h.profile hn hv he (show t < 1 by linarith [ht.2])).det_at_min
      hn (hspace t) hx (continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
        hv.neg.continuousAt)) (hs t ht x hx) hp hmax
    rw [heq] at hlower
    exact ⟨_, (hder.sub (hd t x)).sub_const M,
      sub_nonpos.mpr (Real.exp_le_exp.mp (le_of_mul_le_mul_left hlower (hc t ht)))⟩
  have h₂ : ∀ t ∈ Icc 0 (1/2:ℝ), ∀ x ∈ closedBall (0 : ComplexModel n) 1,
      W t x - F t x - M ≤ 0 := by
    apply parabolic_nonpos (by norm_num : (0:ℝ) < 1/2) (F := fun t x => W t x - F t x - M)
      ((hW.sub hf.continuous).sub continuousOn_const)
      (fun x hx => sub_nonpos.mpr (hi' x hx).2)
      (fun t ht x hx => sub_nonpos.mpr (hl' t ht x hx).2)
    intro t ht x hx hm
    have hmax : IsLocalMax (fun z => W t z - F t z) x := by
      filter_upwards [hm] with z hz
      exact (sub_le_sub_iff_right M).mp hz
    obtain ⟨hp,d,hder,heq⟩ := hf.equation t ht x hx
    have hupper := (h.profile hn hv he (show t < 1 by linarith [ht.2])).det_at_max
      hn (hspace t) hx (continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
        hv.neg.continuousAt)) (hs t ht x hx) hp hmax
    rw [heq] at hupper
    exact ⟨_, ((hd t x).sub hder).sub_const M,
      sub_nonpos.mpr (Real.exp_le_exp.mp (le_of_mul_le_mul_left hupper (hc t ht)))⟩
  intro t ht x hx
  change dist (W t x) (F t x) ≤ M
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith only [h₁ t ht x hx], sub_nonpos.mp (h₂ t ht x hx)⟩

/-- A uniform limit of the smooth compatible approximants for a bounded
weak solution must agree with its shrinking profile. -/
theorem BoundedSolution.approximation_eq
    {U : ℕ → ℝ → ComplexModel n → ℝ} {V : ℝ → ComplexModel n → ℝ}
    (h : BoundedSolution Λ u) (hn : 0 < n) (hv : Continuous v)
    (he : EqOn v u (complexUnitBall n)) (hb : EqOn v 0 (sphere (0 : ComplexModel n) 1))
    (happ : DoApproximation (coefficient Λ u) v U V) :
    ∀ t ∈ Icc 0 (1/2:ℝ), EqOn (V t) (fun x => (1-t)*v x) (closedBall (0 : ComplexModel n) 1) := by
  intro t ht x hx
  change V t x = (1-t)*v x
  by_contra hne
  let ε := dist (V t x) ((1-t)*v x) / 2
  have hε : 0 < ε := half_pos (dist_pos.mpr hne)
  obtain ⟨j,hj⟩ := (Metric.tendstoUniformlyOn_iff.mp happ.uniform ε hε).exists
  have hclose (s : ℝ) (hs : s ∈ Icc 0 (1/2:ℝ)) (z : ComplexModel n)
      (hz : z ∈ closedBall 0 1) : dist (V s z) (U j s z) < ε :=
    hj (s,z) ⟨hs,hz⟩
  have hi (z : ComplexModel n) (hz : z ∈ closedBall 0 1) : dist (v z) (U j 0 z) ≤ ε := by
    rw [← happ.initial hz]
    exact (hclose 0 ⟨le_rfl,by norm_num⟩ z hz).le
  have hl (s : ℝ) (hs : s ∈ Icc 0 (1/2:ℝ)) (z : ComplexModel n)
      (hz : z ∈ sphere 0 1) : dist ((1-s)*v z) (U j s z) ≤ ε := by
    have htrace := (hclose s hs z (sphere_subset_closedBall hz)).le
    simpa only [hb hz, happ.boundary s hs hz, Pi.zero_apply, mul_zero] using htrace
  have hcmp := h.profile_contraction hn hv he (happ.flow j) hi hl t ht x hx
  have hdist := (dist_triangle_right (V t x) ((1-t)*v x) (U j t x)).trans_lt
    (add_lt_add_of_lt_of_le (hclose t ht x hx) hcmp)
  unfold ε at hdist
  linarith only [hdist]

end PDEWeak
