import PDEWeak.TimeMaximum
import PDEWeak.LowerTests
import PDEWeak.UpperTests

/-!
# Comparing a Bedford–Taylor evolution to a classical solution

For the explicit evolution in Proposition 3.3 it suffices to have time
derivatives and continuous spatial densities. At a spatial extremum, the
classical solution shifted by a constant is a test for the weak solution.
The monotonicity of the exponential then orders the time derivatives.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric Set Filter TopologicalSpace
open scoped ComplexOrder Topology ContDiff
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian complexHessian_add complexHessian_const)
noncomputable section
namespace PDEWeak

variable {n : ℕ} {Ω : Opens (ComplexModel n)} {x : ComplexModel n}
  {u v f : ComplexModel n → ℝ}

/-- Compare the densities at a local spatial maximum, with no requirement
that the potentials already agree at that point. -/
theorem BTSolution.det_at_max (h : BTSolution Ω u f) (hn : 0 < n)
    (hu : ContinuousOn u Ω) (hx : x ∈ Ω) (hf : ContinuousAt f x)
    (hv : ContDiffAt ℝ 2 v x) (hp : (complexHessian v x).PosDef)
    (hm : IsLocalMax (fun y => u y - v y) x) :
    f x ≤ (complexHessian v x).det.re := by
  let q := v + (fun _ => u x - v x)
  have hq : complexHessian q x = complexHessian v x := by
    unfold q
    rw [complexHessian_add hv contDiffAt_const, complexHessian_const, add_zero]
  rw [← hq]
  apply h.upper_det hn hu hx hf.lowerSemicontinuousAt (hv.add contDiffAt_const)
  · exact hq.symm ▸ hp.posSemidef
  · simp
  · filter_upwards [hm] with y hy
    change u y - v y ≤ u x - v x at hy
    change u y ≤ v y + (u x - v x)
    linarith

theorem BTSolution.det_at_min (h : BTSolution Ω u f) (hn : 0 < n)
    (hu : ContinuousOn u Ω) (hx : x ∈ Ω) (hf : ContinuousAt f x)
    (hv : ContDiffAt ℝ 2 v x) (hp : (complexHessian v x).PosDef)
    (hm : IsLocalMax (fun y => v y - u y) x) :
    (complexHessian v x).det.re ≤ f x := by
  let q := v + (fun _ => u x - v x)
  have hq : complexHessian q x = complexHessian v x := by
    unfold q
    rw [complexHessian_add hv contDiffAt_const, complexHessian_const, add_zero]
  rw [← hq]
  apply h.lower_det hn hu hx hf.upperSemicontinuousAt (hv.add contDiffAt_const)
  · exact hq.symm ▸ hp
  · simp
  · filter_upwards [hm] with y hy
    change v y - u y ≤ v x - u x at hy
    change v y + (u x - v x) ≤ u y
    linarith

/-- Uniqueness against a classical competitor for the time-dependent
equation det(HU) = c(t) exp(∂ₜU) on the unit ball. Here the weak solution
has a pointwise time derivative which is continuous in space. No spatial
differentiability of that solution or estimates on second time derivatives
are assumed. -/
theorem parabolic_agree (hn : 0 < n) {T : ℝ} (hT : 0 < T)
    {W V D : ℝ → ComplexModel n → ℝ} {c : ℝ → ℝ}
    (hW : ContinuousOn (Function.uncurry W) (Icc 0 T ×ˢ closedBall (0 : ComplexModel n) 1))
    (hV : ContinuousOn (Function.uncurry V) (Icc 0 T ×ˢ closedBall (0 : ComplexModel n) 1))
    (hi : ∀ x ∈ closedBall (0 : ComplexModel n) 1, V 0 x = W 0 x)
    (hb : ∀ t ∈ Icc 0 T, ∀ x ∈ sphere (0 : ComplexModel n) 1, V t x = W t x)
    (hc : ∀ t ∈ Ioc 0 T, 0 < c t)
    (hw : ∀ t ∈ Ioc 0 T, BTSolution (⟨ball 0 1, isOpen_ball⟩ : Opens (ComplexModel n))
      (W t) (fun x => c t * Real.exp (D t x)))
    (hd : ∀ t ∈ Ioc 0 T, ∀ x ∈ ball (0 : ComplexModel n) 1, ContinuousAt (D t) x ∧
      HasDerivAt (fun s => W s x) (D t x) t)
    (hv : ∀ t ∈ Ioc 0 T, ∀ x ∈ ball (0 : ComplexModel n) 1, ContDiffAt ℝ 2 (V t) x ∧
      (complexHessian (V t) x).PosDef ∧ ∃ d, HasDerivAt (fun s => V s x) d t ∧
        (complexHessian (V t) x).det.re = c t * Real.exp d) :
    ∀ t ∈ Icc 0 T, EqOn (V t) (W t) (closedBall (0 : ComplexModel n) 1) := by
  have hspace (t : ℝ) (ht : t ∈ Ioc 0 T) : ContinuousOn (W t) (ball 0 1) := by
    exact hW.comp (f := fun x => (t,x)) (by fun_prop) (fun _ hx =>
      ⟨⟨ht.1.le, ht.2⟩, ball_subset_closedBall hx⟩)
  have h₁ : ∀ t ∈ Icc 0 T, ∀ x ∈ closedBall (0 : ComplexModel n) 1, V t x - W t x ≤ 0 := by
    apply parabolic_nonpos hT (F := fun t x => V t x - W t x) (hV.sub hW)
      (fun _ hx => sub_nonpos.mpr (hi _ hx).le)
      (fun _ ht _ hx => sub_nonpos.mpr (hb _ ht _ hx).le)
    intro t ht x hx hm
    obtain ⟨hs,hp,d,hder,he⟩ := hv t ht x hx
    obtain ⟨hf,htime⟩ := hd t ht x hx
    have hl := (hw t ht).det_at_min hn (hspace t ht) hx
      (continuousAt_const.mul (Real.continuous_exp.continuousAt.comp hf)) hs hp hm
    rw [he] at hl
    exact ⟨_, hder.sub htime, sub_nonpos.mpr
      (Real.exp_le_exp.mp (le_of_mul_le_mul_left hl (hc t ht)))⟩
  have h₂ : ∀ t ∈ Icc 0 T, ∀ x ∈ closedBall (0 : ComplexModel n) 1, W t x - V t x ≤ 0 := by
    apply parabolic_nonpos hT (F := fun t x => W t x - V t x) (hW.sub hV)
      (fun _ hx => sub_nonpos.mpr (hi _ hx).ge)
      (fun _ ht _ hx => sub_nonpos.mpr (hb _ ht _ hx).ge)
    intro t ht x hx hm
    obtain ⟨hs,hp,d,hder,he⟩ := hv t ht x hx
    obtain ⟨hf,htime⟩ := hd t ht x hx
    have hl := (hw t ht).det_at_max hn (hspace t ht) hx
      (continuousAt_const.mul (Real.continuous_exp.continuousAt.comp hf)) hs hp hm
    rw [he] at hl
    exact ⟨_, htime.sub hder, sub_nonpos.mpr
      (Real.exp_le_exp.mp (le_of_mul_le_mul_left hl (hc t ht)))⟩
  exact fun t ht x hx => le_antisymm (sub_nonpos.mp (h₁ t ht x hx)) (sub_nonpos.mp (h₂ t ht x hx))

end PDEWeak
