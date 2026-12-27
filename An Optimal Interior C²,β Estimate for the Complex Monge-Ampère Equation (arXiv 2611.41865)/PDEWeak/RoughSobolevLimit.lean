import PDEWeak.RoughPoissonGreen
import PDEWeak.RoughConvergence
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Limits and uniqueness of weak real Hessian entries

For the cofactor identity one can take limits one real entry at a time.
Only the functions and the entry in question have to converge in L².
The classical approximants only need to be C² on the open ball.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open MeasureTheory Metric Set Filter
open scoped ContDiff Topology ENNReal
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak.RoughPoisson
variable {n : ℕ} {o a b : ComplexModel n} {r : ℝ}
  {u F G ψ : ComplexModel n → ℝ} {q : ℕ → ComplexModel n → ℝ}
local notation "X" => ComplexModel n
local notation "μ" => volume.restrict (ball o r)

/-- Uniqueness of the representative follows from smooth compactly supported tests. -/
theorem Entry.unique (hF : Entry o r u a b F) (hG : Entry o r u a b G)
    (hf : MemLp F 2 μ) (hg : MemLp G 2 μ) : F =ᵐ[μ] G := by
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi : IntegrableOn (F - G) (ball o r) volume := (hf.sub hg).integrable (by norm_num)
  have hz : ∀ᵐ x ∂volume, x ∈ ball o r → (F-G) x = 0 := by
    apply isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrableOn
    intro φ hφ _ ht
    simp only [Pi.sub_apply,smul_eq_mul,mul_comm (φ _),sub_mul]
    rw [integral_sub (test_integrable hf (by norm_num) hφ ht)
      (test_integrable hg (by norm_num) hφ ht),hF φ hφ ht,hG φ hφ ht,sub_self]
  filter_upwards [ae_restrict_of_ae hz,ae_restrict_mem measurableSet_ball] with x hx hmem
  exact sub_eq_zero.mp (hx hmem)

/-- Localize a compactly supported test to avoid imposing boundary regularity. -/
theorem Entry.of_contDiffOn (hu : ContDiffOn ℝ 2 u (ball o r)) (a b : X) :
    Entry o r u a b (fun x => fderiv ℝ (fderiv ℝ u) x a b) := by
  intro φ hφ ht
  obtain ⟨s,hs,hsub⟩ := exists_lt_subset_ball (isClosed_tsupport φ) ht
  have hv (x : X) (hx : x ∈ closedBall o s) : ContDiffAt ℝ 2 u x :=
    hu.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball hs hx))
  exact classical_entry hv a b φ hφ hsub

private theorem test_eq_set (ht : tsupport ψ ⊆ ball o r) (F : X → ℝ) :
    (∫ x, F x * ψ x) = ∫ x in ball o r, F x * ψ x :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (mt (@ht x) hx),mul_zero])).symm

/-- Pair L² convergence with a fixed L² function. -/
theorem integral_mul_limit {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {v φ : Y → ℝ} {w : ℕ → Y → ℝ}
    (hm : ∀ j, AEStronglyMeasurable (w j) ν) (hu : MemLp v 2 ν)
    (hl : Tendsto (fun j => eLpNorm (w j - v) 2 ν) atTop (𝓝 0)) (hp : MemLp φ 2 ν) :
    Tendsto (fun j => ∫ x, w j x * φ x ∂ν) atTop (𝓝 (∫ x, v x * φ x ∂ν)) := by
  have hq' : ∀ᶠ j in atTop, MemLp (w j) 2 ν := by
    filter_upwards [hl.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with j hj
    have hdiff : MemLp (w j - v) 2 ν := ⟨(hm j).sub hu.1,hj⟩
    simpa only [sub_add_cancel] using hdiff.add hu
  classical
  let W (j : ℕ) := if MemLp (w j) 2 ν then w j else v
  have hw (j : ℕ) : MemLp (W j) 2 ν := by
    unfold W
    split <;> assumption
  have he : W =ᶠ[atTop] w := hq'.mono fun _ hj => if_pos hj
  have hc : Tendsto (fun j => (hw j).toLp (W j)) atTop (𝓝 (hu.toLp v)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    exact hl.congr' (he.mono fun _ hj => by simp only [hj])
  have hi (g : Y → ℝ) (hg : MemLp g 2 ν) :
      inner ℝ (hp.toLp φ) (hg.toLp g) = ∫ x, g x * φ x ∂ν := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hp.coeFn_toLp,hg.coeFn_toLp] with x hx hy
    rw [hx,hy,Real.inner_apply,mul_comm]
  rw [← hi v hu]
  refine ((tendsto_const_nhds (x := hp.toLp φ)).inner hc).congr' ?_
  filter_upwards [he] with j hj
  rw [hi,hj]

/-- L² convergence gives convergence against every fixed smooth test. -/
theorem test_limit (hq : ∀ j, ContinuousOn (q j) (ball o r)) (hu : MemLp u 2 μ)
    (hl : Tendsto (fun j => eLpNorm (fun x => q j x - u x) 2 μ) atTop (𝓝 0))
    (hψ : ContDiff ℝ ∞ ψ) (ht : tsupport ψ ⊆ ball o r) :
    Tendsto (fun j => ∫ x, q j x * ψ x) atTop (𝓝 (∫ x, u x * ψ x)) := by
  simp_rw [test_eq_set ht]
  exact integral_mul_limit (fun j => (hq j).aestronglyMeasurable measurableSet_ball)
    hu hl (memLp_on_ball hψ.continuous.continuousOn 2)

/-- Closure of the weak second derivative under L² convergence of the
potential and the selected Hessian entry. -/
theorem Entry.of_limit (hq : ∀ j, ContDiffOn ℝ 2 (q j) (ball o r))
    (hu : MemLp u 2 μ) (hg : MemLp G 2 μ)
    (hu' : Tendsto (fun j => eLpNorm (fun x => q j x - u x) 2 μ) atTop (𝓝 0))
    (hg' : Tendsto (fun j => eLpNorm
      (fun x => fderiv ℝ (fderiv ℝ (q j)) x a b - G x) 2 μ) atTop (𝓝 0)) :
    Entry o r u a b G := by
  have hd (j : ℕ) : ContinuousOn
      (fun x => fderiv ℝ (fderiv ℝ (q j)) x a b) (ball o r) := by
    intro x hx
    have hdx : ContDiffAt ℝ 1 (fderiv ℝ (q j)) x :=
      ((hq j).contDiffAt (isOpen_ball.mem_nhds hx)).fderiv_right (by norm_num)
    exact (((hdx.continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).clm_apply continuousAt_const).continuousWithinAt
  intro φ hφ ht
  have hleft := test_limit hd hg hg' hφ ht
  have hright := test_limit (fun j => (hq j).continuousOn) hu hu'
    (smooth_second hφ a b) ((support_second φ a b).trans ht)
  exact tendsto_nhds_unique hleft (hright.congr fun j =>
    (Entry.of_contDiffOn (hq j) a b φ hφ ht).symm)

/-- The bounded convergence formulation used for simultaneous mollifications. -/
theorem Entry.of_boundedLimit (hq : ∀ j, ContDiffOn ℝ 2 (q j) (ball o r))
    (hu : Rough.BoundedLimit o r q u)
    (hg : Rough.BoundedLimit o r (fun j x => fderiv ℝ (fderiv ℝ (q j)) x a b) G) :
    Entry o r u a b G :=
  Entry.of_limit hq (hu.memLp 2) (hg.memLp 2)
    (hu.tendsto_eLpNorm 2 (by norm_num)) (hg.tendsto_eLpNorm 2 (by norm_num))

end PDEWeak.RoughPoisson
