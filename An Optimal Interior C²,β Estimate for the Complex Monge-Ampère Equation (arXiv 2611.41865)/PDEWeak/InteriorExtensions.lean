import PDEWeak.Charts
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Continuous representatives from the interior Hölder hypotheses

Uniform continuity first gives boundary values on the closed ball.
Tietze extension supplies ambient representatives for the Green kernels.
The Bedford–Taylor equation and gradient estimates depend only on the
restrictions to the open ball.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
open Metric Set MeasureTheory TopologicalSpace InteriorCMA
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocallyBoundedPshOn)
open KEBall.BedfordTaylor
open scoped Topology NNReal
noncomputable section
namespace PDEWeak

private theorem extend_uniform {E : Type*} [MetricSpace E] {s : Set E} {u : E → ℝ}
    (h : UniformContinuousOn u s) : ∃ v : E → ℝ, Continuous v ∧ EqOn u v s := by
  have hi := (isUniformEmbedding_set_inclusion (subset_closure (s := s))).isUniformInducing
  have hd := (denseRange_inclusion_iff (subset_closure (s := s))).2 subset_rfl
  have hu := uniformContinuousOn_iff_restrict.mp h
  have hc := (uniformContinuous_uniformly_extend hi hd hu).continuous
  obtain ⟨v, hv⟩ := ContinuousMap.exists_restrict_eq isClosed_closure ⟨_, hc⟩
  refine ⟨v, v.continuous, ?_⟩
  intro x hx
  exact ((DFunLike.congr_fun hv ⟨x, subset_closure hx⟩).trans
    (uniformly_extend_of_ind hi hd hu ⟨x, hx⟩)).symm

private theorem density_uniform {E : Type*} [MetricSpace E] {s : Set E} {f : E → ℝ}
    {β L : ℝ} (hb : 0 < β)
    (hh : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ L * dist y x ^ β) : UniformContinuousOn f s := by
  have hc : Continuous (fun d : ℝ => L * d ^ β) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hb.le))
  refine Metric.uniformContinuousOn_iff.mpr ?_
  intro ε hε
  have h0 : L * (0:ℝ) ^ β < ε := by rwa [Real.zero_rpow hb.ne', mul_zero]
  obtain ⟨δ, hδ, hlt⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt (gt_mem_nhds h0))
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy
  rw [Real.dist_eq]
  refine (hh x hx y hy).trans_lt (hlt ?_)
  simpa [mem_ball, Real.dist_eq, abs_of_nonneg dist_nonneg, dist_comm y x] using hxy

variable {n : ℕ} {u v f : ComplexModel n → ℝ} {o : ComplexModel n} {α β K L : ℝ}

private theorem potential_uniform (ha : 0 < α) (hK : 0 < K)
    (grad : GradientBound u (ball o 2) α K) : UniformContinuousOn u (ball o 2) := by
  let C : ℝ≥0 := ⟨K * 2 ^ α + ‖fderiv ℝ u o‖, by positivity⟩
  have hbound (x : ComplexModel n) (hx : x ∈ ball o 2) : ‖fderiv ℝ u x‖₊ ≤ C := by
    have h := grad.holder o (mem_ball_self (by norm_num)) x hx
    change ‖fderiv ℝ u x‖ ≤ K * 2 ^ α + ‖fderiv ℝ u o‖
    exact (norm_le_norm_sub_add _ _).trans (add_le_add_left
      (h.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (mem_ball.mp hx).le ha.le) hK.le)) _)
  exact ((convex_ball o 2).lipschitzOnWith_of_nnnorm_fderiv_le grad.diff hbound).uniformContinuousOn

/-- Extend only the potential. In the rough density case the density has
no prescribed modulus of continuity. -/
theorem potential_extension (ha : 0 < α) (hK : 0 < K)
    (grad : GradientBound u (ball o 2) α K) :
    ∃ v : ComplexModel n → ℝ, Continuous v ∧ EqOn u v (ball o 2) :=
  extend_uniform (potential_uniform ha hK grad)

/-- The real gradient and its Hölder bound are unchanged on an open set
where the two potentials agree. -/
theorem gradient_congr {s : Set (ComplexModel n)} (hs : IsOpen s) (he : EqOn u v s)
    (hg : GradientBound u s α K) : GradientBound v s α K := by
  have h (x : ComplexModel n) (hx : x ∈ s) : v =ᶠ[𝓝 x] u :=
    he.symm.eventuallyEq_of_mem (hs.mem_nhds hx)
  refine ⟨fun x hx => (hg.diff x hx).congr_of_eventuallyEq (h x hx), ?_⟩
  intro x hx y hy
  rw [(h y hy).fderiv_eq, (h x hx).fderiv_eq]
  exact hg.holder x hx y hy

/-- Equality of potentials on the domain preserves the local equation. -/
theorem BTSolution.congr_potential {Ω : Opens (ComplexModel n)}
    (hs : BTSolution Ω u f) (he : EqOn u v Ω) : BTSolution Ω v f := by
  have hp : IsLocallyBoundedPshOn Ω v := by
    refine ⟨?_, ?_⟩
    · intro x hx
      apply (hs.equation.1.1 x hx).congr
      filter_upwards [Ω.isOpen.eventually_mem hx] with y hy
      exact congrArg (fun z : ℝ => (z : EReal)) (he hy)
    · intro x hx
      obtain ⟨V, hxV, hV, C, hC⟩ := hs.equation.1.2 x hx
      refine ⟨V, hxV, hV, C, ?_⟩
      intro y hy
      rw [← he (hV hy)]
      exact hC y hy
  refine ⟨hs.nonnegative, hs.measurable, ?_⟩
  rw [← hs.top_eq, topMeasure_congr hs.equation.1 hp he]
  exact isLocalBedfordTaylorMeasure_top hp

/-- Construct the continuous ambient inputs using only the interior
gradient and density Hölder estimates and the Bedford–Taylor equation. -/
theorem interior_extensions (hs : BTSolution (interiorBall o) u f)
    (ha : 0 < α) (hb : 0 < β) (hK : 0 < K)
    (grad : GradientBound u (ball o 2) α K)
    (hh : ∀ x ∈ ball o 2, ∀ y ∈ ball o 2, |f x - f y| ≤ L * dist y x ^ β) :
    ∃ v g : ComplexModel n → ℝ, Continuous v ∧ Continuous g ∧ EqOn u v (ball o 2) ∧
      EqOn f g (ball o 2) ∧ BTSolution (interiorBall o) v g := by
  obtain ⟨v, hv, heu⟩ := potential_extension ha hK grad
  obtain ⟨g, hg, hef⟩ := extend_uniform (density_uniform hb hh)
  refine ⟨v, g, hv, hg, heu, hef, (hs.congr_potential heu).congr_ae ?_⟩
  filter_upwards [ae_restrict_mem (interiorBall o).isOpen.measurableSet] with x hx
  exact hef hx

end PDEWeak
