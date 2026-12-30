import KahlerRigidity.ExtremalSplitLinear

/-!
# Splitting a line at an extremal of arbitrary positive order

The order and growth hypotheses imply the sharp polynomial bound
centered at the specified zero. Heat frequency equality produces a
parallel field, whose scalar primitives give a nonconstant function
of linear growth. The geometric line splitting can then be applied
to the factor at each stage of the iteration in Section 3.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open PoincareMT PoincareMT.RiemannianMetric
open scoped Manifold ContDiff

namespace KahlerRigidity.KahlerFactor

open Liu Liu.ParallelComplexStructure ExtremalSplit

universe u
variable {n : ℕ}

theorem linear_of_extremal (Y : KahlerFactor.{u} (n+1)) (h : Y.Extremal) :
    ∃ f ∈ O (n+1) Y.p 1, ∃ q, f q ≠ f Y.p := by
  obtain ⟨f,d,hf,hd,ho,he⟩ := h
  obtain ⟨hnc,hz,_,hM,hpow⟩ := Y.realized_degree f hf hd ho he
  let : ProperSpace Y.X := proper_of_complete Y.complete Y.intrinsic
  have hcont : MDifferentiable 𝓘(ℂ, Fin (n+1) → ℂ) 𝓘(ℂ,ℂ) f.val := f.property
  have hb (x : Y.X) : ‖f.val x‖ ≤ maxModulus Y.p f.val 1 * dist Y.p x ^ d := by
    by_cases hx : Y.p = x
    · subst x
      rw [hz,norm_zero]
      positivity
    have hpos := dist_pos.mpr hx
    exact ((maxModulus_spec Y.p hcont.continuous hpos).2 x le_rfl).trans_eq (hpow _ hpos)
  have hne : ∃ x, (f.val x).re ≠ 0 ∨ (f.val x).im ≠ 0 := by
    by_contra! h'
    exact hf (Subtype.ext (funext fun x => Complex.ext (h' x).1 (h' x).2))
  obtain ⟨x,hx⟩ := hne
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (2*n+1+1))) Y.X := Y.realCharts
  let _ : IsManifold (𝓡 (2*n+1+1)) ∞ Y.X := Y.smooth
  obtain ⟨hs,hl⟩ := Y.K.smooth_and_linear Y.compatible hcont
  obtain ⟨hu,hv⟩ := smooth_parts hs
  obtain ⟨W,hW,hpar,hw⟩ := parallel_of_sharp (r:=2*n+1) Y.K Y.nonnegative
    (by omega) Y.complete Y.intrinsic hu hv (Y.K.isCR_of_mvfderiv hs hl) hd hM
    (fun y => (Complex.abs_re_le_norm _).trans (hb y))
    (fun y => (Complex.abs_im_le_norm _).trans (hb y)) hx
  exact linear_of_parallel (r:=2*n+1) Y.K Y.compatible rfl
    Y.complete Y.intrinsic W hW hpar hw Y.p

/-- Theorem 2.5 in the form needed at a positive-dimensional stage. -/
theorem split_of_extremal (Y : KahlerFactor.{u} (n+1)) (h : Y.Extremal) :
    Nonempty (Split Y n) := by
  obtain ⟨f,hf,hne⟩ := Y.linear_of_extremal h
  exact Y.split_of_linear hf hne

/-- The geometric splitting input for the entire iteration, at every
dimension up to the initial dimension. -/
theorem splittingThrough (n : ℕ) : SplittingThrough.{u} n :=
  splittingThrough_of_linear n (fun _ _ Y => Y.linear_of_extremal)

end KahlerRigidity.KahlerFactor
