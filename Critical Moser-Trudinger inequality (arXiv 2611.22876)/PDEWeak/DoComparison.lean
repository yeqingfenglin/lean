import PDEWeak.Parabolic

/-!
# Stability of the approximating parabolic Dirichlet problems

The comparison argument allows different initial and lateral data.
It propagates their uniform error with constant one. Completeness then
gives the limit on the full closed cylinder, including both traces.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
open Metric Set Filter TopologicalSpace
open scoped ComplexOrder Topology ContDiff
open KEBall.BedfordTaylor (isSmoothPshOn_of_coordinateHessian)
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian IsSmoothPshOn)

namespace PDEWeak

/-- The equation and regularity of each smooth approximation. The data
on the parabolic boundary can vary with the approximation index. -/
structure DoFlow {n : ℕ} (b : ℝ) (U : ℝ → ComplexModel n → ℝ) : Prop where
  continuous : ContinuousOn (Function.uncurry U)
    (Icc 0 (1/2 : ℝ) ×ˢ closedBall (0 : ComplexModel n) 1)
  smooth : ∀ t ∈ Ioc 0 (1/2 : ℝ), ContDiffOn ℝ ∞ (U t) (closedBall (0 : ComplexModel n) 1)
  equation : ∀ t ∈ Ioc 0 (1/2 : ℝ), ∀ x ∈ ball (0 : ComplexModel n) 1,
    (complexHessian (U t) x).PosDef ∧ ∃ d, HasDerivAt (fun s => U s x) d t ∧
      (complexHessian (U t) x).det.re = ((1-t)^n * b) * Real.exp d

variable {n : ℕ} {b : ℝ} {U V : ℝ → ComplexModel n → ℝ}

/-- A constant upper bound on the boundary difference holds throughout
the cylinder. No time regularity at zero is needed. -/
theorem DoFlow.compare (hU : DoFlow b U) (hV : DoFlow b V)
    (hn : 0 < n) (hb : 0 < b) {M : ℝ}
    (hi : ∀ x ∈ closedBall (0 : ComplexModel n) 1, U 0 x - V 0 x ≤ M)
    (hl : ∀ t ∈ Icc 0 (1/2 : ℝ), ∀ x ∈ sphere (0 : ComplexModel n) 1, U t x - V t x ≤ M) :
    ∀ t ∈ Icc 0 (1/2 : ℝ), ∀ x ∈ closedBall (0 : ComplexModel n) 1, U t x - V t x ≤ M := by
  suffices h : ∀ t ∈ Icc 0 (1/2 : ℝ), ∀ x ∈ closedBall (0 : ComplexModel n) 1,
      U t x - V t x - M ≤ 0 from fun t ht x hx => sub_nonpos.mp (h t ht x hx)
  apply parabolic_nonpos (by norm_num : (0 : ℝ) < 1/2)
    (F := fun t x => U t x - V t x - M)
    ((hU.continuous.sub hV.continuous).sub continuousOn_const)
    (fun x hx => sub_nonpos.mpr (hi x hx))
    (fun t ht x hx => sub_nonpos.mpr (hl t ht x hx))
  intro t ht x hx hm
  have hmax : IsLocalMax (fun y => U t y - V t y) x := by
    filter_upwards [hm] with y hy
    exact (sub_le_sub_iff_right M).mp hy
  let Ω : Opens (ComplexModel n) := ⟨ball 0 1, isOpen_ball⟩
  have hs : IsSmoothPshOn Ω (U t) := isSmoothPshOn_of_coordinateHessian
    ((hU.smooth t ht).mono ball_subset_closedBall)
    (fun y hy => (hU.equation t ht y hy).1.posSemidef)
  have hu : ContDiffAt ℝ 2 (U t) x :=
    ((hU.smooth t ht).contDiffAt (closedBall_mem_nhds_of_mem hx)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hv : ContDiffAt ℝ 2 (V t) x :=
    ((hV.smooth t ht).contDiffAt (closedBall_mem_nhds_of_mem hx)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hf : ContinuousAt (fun y => (complexHessian (U t) y).det.re) x :=
    Complex.continuous_re.continuousAt.comp
      (continuous_id.matrix_det.continuousAt.comp (InteriorCMA.hessian_continuous_at hu))
  obtain ⟨_,d,hd,he⟩ := hU.equation t ht x hx
  obtain ⟨hp,e,hder,he'⟩ := hV.equation t ht x hx
  have hdet := (BTSolution.of_smooth hs).det_at_max hn hs.1.continuousOn hx hf hv hp hmax
  change (complexHessian (U t) x).det.re ≤ (complexHessian (V t) x).det.re at hdet
  rw [he,he'] at hdet
  have hc := mul_pos (pow_pos (show 0 < 1-t by linarith [ht.2]) n) hb
  exact ⟨_,(hd.sub hder).sub_const M,
    sub_nonpos.mpr (Real.exp_le_exp.mp (le_of_mul_le_mul_left hdet hc))⟩

/-- Supremum norm contraction with respect to both traces. -/
theorem DoFlow.contraction (hU : DoFlow b U) (hV : DoFlow b V)
    (hn : 0 < n) (hb : 0 < b) {M : ℝ}
    (hi : ∀ x ∈ closedBall (0 : ComplexModel n) 1, dist (U 0 x) (V 0 x) ≤ M)
    (hl : ∀ t ∈ Icc 0 (1/2 : ℝ), ∀ x ∈ sphere (0 : ComplexModel n) 1,
      dist (U t x) (V t x) ≤ M) :
    ∀ t ∈ Icc 0 (1/2 : ℝ), ∀ x ∈ closedBall (0 : ComplexModel n) 1,
      dist (U t x) (V t x) ≤ M := by
  have hle {x y : ℝ} (h : dist x y ≤ M) : x - y ≤ M :=
    (le_abs_self _).trans (Real.dist_eq x y ▸ h)
  have hge {x y : ℝ} (h : dist x y ≤ M) : y - x ≤ M := hle ((dist_comm y x).trans_le h)
  have h₁ := hU.compare hV hn hb (fun x hx => hle (hi x hx))
    (fun t ht x hx => hle (hl t ht x hx))
  have h₂ := hV.compare hU hn hb (fun x hx => hge (hi x hx))
    (fun t ht x hx => hge (hl t ht x hx))
  intro t ht x hx
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [h₂ t ht x hx], h₁ t ht x hx⟩

/-- Uniform convergence of the initial and lateral data forces uniform
convergence of the whole sequence of potentials. -/
theorem do_uniform_limit {n : ℕ} {b : ℝ} (hn : 0 < n) (hb : 0 < b)
    {U : ℕ → ℝ → ComplexModel n → ℝ} {v : ComplexModel n → ℝ} {φ : ℕ → ℝ → ℝ}
    (hU : ∀ j, DoFlow b (U j))
    (hi : TendstoUniformlyOn (fun j => U j 0) v atTop (closedBall (0 : ComplexModel n) 1))
    (hl : ∀ j, ∀ t ∈ Icc 0 (1/2 : ℝ), ∀ x ∈ sphere (0 : ComplexModel n) 1, U j t x = φ j t)
    (hp : TendstoUniformlyOn φ 0 atTop (Icc 0 (1/2 : ℝ))) :
    ∃ V : ℝ → ComplexModel n → ℝ,
      TendstoUniformlyOn (fun j => Function.uncurry (U j)) (Function.uncurry V) atTop
        (Icc 0 (1/2 : ℝ) ×ˢ closedBall (0 : ComplexModel n) 1) ∧
      EqOn (V 0) v (closedBall (0 : ComplexModel n) 1) ∧
      (∀ t ∈ Icc 0 (1/2 : ℝ), EqOn (V t) 0 (sphere (0 : ComplexModel n) 1)) := by
  let K := Icc 0 (1/2 : ℝ) ×ˢ closedBall (0 : ComplexModel n) 1
  have hc : UniformCauchySeqOn (fun j => Function.uncurry (U j)) atTop K := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp hi.uniformCauchySeqOn _ (half_pos hε)
    obtain ⟨L,hL⟩ := Metric.uniformCauchySeqOn_iff.mp hp.uniformCauchySeqOn _ (half_pos hε)
    refine ⟨max N L, ?_⟩
    rintro j hj k hk ⟨t,x⟩ ⟨ht,hx⟩
    have hj' := max_le_iff.mp hj
    have hk' := max_le_iff.mp hk
    refine lt_of_le_of_lt ((hU j).contraction (hU k) hn hb
      (fun y hy => (hN j hj'.1 k hk'.1 y hy).le) ?_ t ht x hx) (half_lt_self hε)
    intro s hs y hy
    rw [hl j s hs y hy, hl k s hs y hy]
    exact (hL j hj'.2 k hk'.2 s hs).le
  have hpoint (p : ℝ × ComplexModel n) :
      ∃ a : ℝ, p ∈ K → Tendsto (fun j => Function.uncurry (U j) p) atTop (𝓝 a) := by
    by_cases h : p ∈ K
    · obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (hc.cauchySeq h)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun hp' => (h hp').elim⟩
  choose W hW using hpoint
  refine ⟨Function.curry W, hc.tendstoUniformlyOn_of_tendsto hW, ?_, ?_⟩
  · intro x hx
    exact tendsto_nhds_unique (hW (0,x) ⟨⟨le_rfl,by norm_num⟩,hx⟩) (hi.tendsto_at hx)
  · intro t ht x hx
    have h : Tendsto (fun j => U j t x) atTop (𝓝 0) :=
      (hp.tendsto_at ht).congr (fun j => (hl j t ht x hx).symm)
    exact tendsto_nhds_unique (hW (t,x) ⟨ht,sphere_subset_closedBall hx⟩) h

end PDEWeak
