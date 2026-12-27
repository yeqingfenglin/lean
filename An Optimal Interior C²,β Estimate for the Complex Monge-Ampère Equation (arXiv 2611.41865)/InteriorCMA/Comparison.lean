import InteriorCMA.Extremum
import InteriorCMA.ClassicalMixed

/-!
# Strict comparison for classical potentials and uniform limits

The maximum argument takes place on each compact test ball. Stability
uses the minimum of the strict determinant gap and a constant shift of
the test function. It requires no convergence of second derivatives.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Metric Set Filter MeasureTheory
open scoped ComplexOrder Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
noncomputable section
namespace InteriorCMA
variable {n : ℕ} {o : ComplexModel n} {u f g : ComplexModel n → ℝ}

theorem classical_comparison (hu : ∀ z ∈ ball o 1, ContDiffAt ℝ 2 u z)
    (he : ∀ z ∈ ball o 1, (complexHessian u z).det.re ≤ f z) :
    StrictComparison o u f := by
  intro x r hr hsub ψ hψ hb
  by_contra! h
  have hx : x ∈ closedBall x r := mem_closedBall_self hr.le
  have hc : ContinuousOn (fun z => ψ z - u z) (closedBall x r) := by
    intro z hz
    exact ((hψ _ hz).1.continuousAt.sub (hu _ (hsub hz)).continuousAt).continuousWithinAt
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall x r).exists_isMaxOn ⟨x,hx⟩ hc
  have hp : 0 < ψ z - u z := (sub_pos.mpr h).trans_le (hm hx)
  have hi : z ∈ ball x r := by
    apply mem_ball.mpr
    apply lt_of_le_of_ne (mem_closedBall.mp hz)
    exact fun heq => hp.not_ge (sub_nonpos.mpr (hb z (mem_sphere.mpr heq)))
  have hmin : IsLocalMin (fun y => u y - ψ y) z := by
    filter_upwards [isOpen_ball.eventually_mem hi] with y hy
    have hl : ψ y - u y ≤ ψ z - u z := hm (ball_subset_closedBall hy)
    linarith
  obtain ⟨hs,hpd,hstrict⟩ := hψ z hz
  have hle := det_re_add_ge hpd (hessian_comparison (hu z (hsub hz)) hs hmin)
  rw [add_sub_cancel] at hle
  exact hstrict.not_ge (hle.trans (he _ (hsub hz)))

/-- Stability under uniform convergence of the potential and density.
The density approximants are continuous, the potentials need only satisfy
the comparison statement. -/
theorem StrictComparison.of_uniform {v F : ℕ → ComplexModel n → ℝ}
    (hv : ∀ j, StrictComparison o (v j) (F j))
    (hc : ∀ j, ContinuousOn (F j) (ball o 1))
    (hu : TendstoUniformlyOn v u atTop (ball o 1))
    (hf : TendstoUniformlyOn F f atTop (ball o 1)) :
    StrictComparison o u f := by
  intro x r hr hsub ψ hψ hb
  by_contra! h
  have hx : x ∈ closedBall x r := mem_closedBall_self hr.le
  let D (z : ComplexModel n) := (complexHessian ψ z).det.re
  have hd : ContinuousOn D (closedBall x r) := by
    intro z hz
    exact (Complex.continuous_re.continuousAt.comp
      (continuous_id.matrix_det.continuousAt.comp (hessian_continuous_at (hψ z hz).1))).continuousWithinAt
  have hfc := hf.continuousOn (Eventually.of_forall hc).frequently
  obtain ⟨p,hp,hmin⟩ := (isCompact_closedBall x r).exists_isMinOn
    ⟨x,hx⟩ (hd.sub (hfc.mono hsub))
  have hh : 0 < D p - f p := sub_pos.mpr (hψ p hp).2.2
  let e := (ψ x - u x)/3
  have he : 0 < e := by unfold e; linarith
  obtain ⟨j,hj,hj'⟩ := ((Metric.tendstoUniformlyOn_iff.mp hu e he).and
    (Metric.tendstoUniformlyOn_iff.mp hf _ hh)).exists
  have hval (z) (hz : z ∈ closedBall x r) : |u z - v j z| < e := by
    simpa only [Real.dist_eq] using hj z (hsub hz)
  have hbound : ψ x + -e ≤ v j x := by
    refine hv j x r hr hsub (ψ + (fun _ => -e)) ?_ ?_
    · intro z hz
      obtain ⟨hs,hpd,_⟩ := hψ z hz
      have hgap : D p - f p ≤ D z - f z := hmin hz
      have hdist : |f z - F j z| < D p - f p := by
        simpa only [Real.dist_eq] using hj' z (hsub hz)
      rw [complexHessian_add hs contDiffAt_const, complexHessian_const, add_zero]
      refine ⟨hs.add contDiffAt_const,hpd,?_⟩
      change F j z < D z
      linarith [(abs_lt.mp hdist).1]
    intro z hz
    have ht := (abs_lt.mp (hval _ (sphere_subset_closedBall hz))).2
    rw [Pi.add_apply]
    linarith [hb z hz]
  have ht := (abs_lt.mp (hval _ hx)).1
  unfold e at hbound ht
  linarith

theorem StrictComparison.of_classical_uniform {v : ℕ → ComplexModel n → ℝ}
    (hv : ∀ j, ∀ z ∈ ball o 1, ContDiffAt ℝ 2 (v j) z)
    (hu : TendstoUniformlyOn v u atTop (ball o 1))
    (hf : TendstoUniformlyOn (fun j z => (complexHessian (v j) z).det.re) f atTop (ball o 1)) :
    StrictComparison o u f := by
  refine StrictComparison.of_uniform (fun j => classical_comparison (hv j) (fun _ _ => le_rfl))
    ?_ hu hf
  intro j z hz
  exact (Complex.continuous_re.continuousAt.comp
    (continuous_id.matrix_det.continuousAt.comp (hessian_continuous_at (hv j z hz)))).continuousWithinAt

/-- The remaining scalar Green formula suffices on classical charts. -/
theorem AnalyticInput.classical (hn : 0 < n) (hu : ContDiff ℝ 2 u) (hg : Continuous g)
    (he : ∀ z ∈ ball o 2, (complexHessian u z).PosSemidef ∧ 0 ≤ g z ∧
      (complexHessian u z).det.re = g z ^ n)
    (hs : ∀ t, 0 < t → t ≤ 1/2 → ∀ z ∈ closedBall o 1,
      sphereMean u t z - u z = t^2 / (n:ℝ) * (averageHessian u t z).trace.re) :
    AnalyticInput o u g := by
  refine ⟨classical_comparison (fun _ _ => hu.contDiffAt) ?_,?_,hs⟩
  · exact fun z hz => (he z (ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) hz)).2.2.le
  intro t ht ht1 z hz M hm hm1
  exact classical_mixed hn hu hg (fun y hy =>
    ⟨(he y hy).1,(he y hy).2.1,(he y hy).2.2.ge⟩) ht ht1 hz M hm hm1

end InteriorCMA
