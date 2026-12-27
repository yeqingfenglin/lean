import InteriorCMA.GreenLip
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Green averages gain one continuous derivative

Approximate continuous functions uniformly by smooth functions. The first
difference estimate forces uniform convergence of the derivatives of the
averages. Apply the result to the derivative of a C¹ function to get C².
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric Set MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
namespace InteriorCMA.Regularity

theorem uniform_limit_of_pair_bound {X Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    (d : ℕ → X → Y) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ m n x, dist (d m x) (d n x) ≤ r m + r n) :
    ∃ w : X → Y, TendstoUniformly d w atTop := by
  have hc (x : X) : CauchySeq (fun n => d n x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds (half_pos hε)))
    exact ⟨N,fun m hm n hn => (h m n x).trans_lt (by linarith [hN m hm,hN n hn])⟩
  choose w hw using fun x => cauchySeq_tendsto_of_complete (hc x)
  refine ⟨w, Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [hr.eventually (gt_mem_nhds hε)] with n hn
  intro x
  have hb := le_of_tendsto_of_tendsto' ((hw x).dist (tendsto_const_nhds (x := d n x)))
    (hr.add_const (r n)) (fun m => h m n x)
  rw [zero_add] at hb
  exact hb.trans_lt hn

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u : E → F} {t : ℝ}

theorem G_one (hu : Continuous u) (ht : 0 < t) : ContDiff ℝ 1 (G u t) := by
  let r (j : ℕ) := 1/((j:ℝ)+1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (j : ℕ) : 0 < r j := by unfold r; positivity
  choose v hv hb _ using fun j => hu.exists_contDiff_approx 1
    (ε := fun _ => r j) continuous_const (fun _ => hp j)
  have hf (j : ℕ) : Differentiable ℝ (v j) ∧ Continuous (fderiv ℝ (v j)) :=
    contDiff_one_iff_fderiv.mp (hv j)
  let D (j : ℕ) := G (fderiv ℝ (v j)) t
  have hd (j : ℕ) (x : E) : HasFDerivAt (G (v j) t) (D j x) x :=
    G_deriv (hf j).1 (hf j).2 t x
  let A := 4*((Module.finrank ℝ E:ℝ)+1)/t
  have hr' : Tendsto (fun j => A*r j) atTop (𝓝 0) := by simpa using hr.const_mul A
  have hbound (j k : ℕ) (x : E) : dist (D j x) (D k x) ≤ A*r j + A*r k := by
    have hs : ∀ y, ‖(v j - v k) y‖ ≤ r j + r k := by
      intro y
      rw [Pi.sub_apply,← dist_eq_norm]
      exact (dist_triangle_right _ _ (u y)).trans (add_le_add (hb j y).le (hb k y).le)
    have h := G_deriv_bound ((hv j).continuous.sub (hv k).continuous)
      (add_nonneg (hp j).le (hp k).le) hs ht x
    rw [G_sub (hv j).continuous (hv k).continuous, ((hd j x).sub (hd k x)).fderiv] at h
    rw [dist_eq_norm, ← mul_add]
    exact h
  obtain ⟨w,hw⟩ := uniform_limit_of_pair_bound D _ hr' hbound
  have hv' (x : E) : Tendsto (fun j => G (v j) t x) atTop (𝓝 (G u t x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hr.eventually (gt_mem_nhds hε)] with j hj
    apply lt_of_le_of_lt _ hj
    rw [dist_eq_norm, ← Pi.sub_apply, ← G_sub (hv j).continuous hu]
    exact G_bound ((hv j).continuous.sub hu) (fun y => by
      rw [Pi.sub_apply,← dist_eq_norm]; exact (hb j y).le) ht x
  have hd' (x : E) : HasFDerivAt (G u t) (w x) x :=
    hasFDerivAt_of_tendstoUniformly hw hd hv' x
  apply contDiff_one_iff_fderiv.mpr
  refine ⟨fun x => (hd' x).differentiableAt,?_⟩
  rw [funext fun x => (hd' x).fderiv]
  exact hw.continuous (Eventually.of_forall fun j => continuous_G (hf j).2 t).frequently

theorem G_two (hu : ContDiff ℝ 1 u) (ht : 0 < t) : ContDiff ℝ 2 (G u t) := by
  obtain ⟨hd,hc⟩ := contDiff_one_iff_fderiv.mp hu
  have h (x : E) := G_deriv hd hc t x
  rw [show (2:WithTop ℕ∞) = 1+1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun x => (h x).differentiableAt, by simp, ?_⟩
  rw [funext fun x => (h x).fderiv]
  exact G_one hc ht

theorem green_two {u : E → ℝ} (hu : ContDiff ℝ 1 u) (ht : 0 < t) : ContDiff ℝ 2 (green u t) := by
  rw [← G_real hu.continuous ht.le]
  exact G_two hu ht

end InteriorCMA.Regularity
