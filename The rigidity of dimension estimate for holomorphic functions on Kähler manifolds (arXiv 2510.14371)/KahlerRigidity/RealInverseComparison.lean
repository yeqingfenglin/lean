import KahlerRigidity.RealInverseDisc
import KahlerRigidity.RealInverseContact

/-!
# The comparison property on every complex line

A compactness argument forces a maximum of a penalized function
into the interior unless the comparison holds along the whole line.
Pulling the resulting maximum back by the chart needs only continuity.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter Metric
open scoped Topology ContDiff ComplexConjugate

namespace KahlerRigidity.RealInverse

open PoincareMT PoincareMT.RiemannianMetric Liu
open scoped Manifold Bundle

variable {m n : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}
  (K : ParallelComplexStructure D)

local notation "IR" => (𝓡 m)
local notation "Iℝ" => 𝓘(ℝ, ℝ)
local notation "Iℂ" => 𝓘(ℝ, ℂ)


section Penalty

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

theorem compare_zero_locus {u q : E → ℝ} {b : ℝ}
    (hu : ContinuousOn u (closedBall 0 1)) (hq : Continuous q) (hn : ∀ z, 0 ≤ q z)
    (hb : ∀ z ∈ sphere (0:E) 1, q z = 0 → u z ≤ b)
    (hm : ∀ a : ℝ, ∀ z ∈ ball (0:E) 1, ¬ IsLocalMax (fun w => u w + a * q w) z)
    {x : E} (hx : x ∈ closedBall 0 1) (hqx : q x = 0) : u x ≤ b := by
  by_contra! hgt
  let A := {z ∈ sphere (0:E) 1 | u x ≤ u z}
  have ha : IsCompact A :=
    (isCompact_closedBall (0:E) 1).of_isClosed_subset
      (isClosed_sphere.isClosed_le continuousOn_const (hu.mono sphere_subset_closedBall))
      (fun _ hz => sphere_subset_closedBall hz.1)
  have hq' (z : E) (hz : z ∈ A) : 0 < q z := by
    refine lt_of_le_of_ne (hn z) (fun h => ?_)
    exact hgt.not_ge (hz.2.trans (hb z hz.1 h.symm))
  obtain ⟨C,hC⟩ := ha.exists_bound_of_continuousOn (f:=fun z => (u z - u x) / q z)
    (((hu.mono (fun _ hz => sphere_subset_closedBall hz.1)).sub continuousOn_const).div
      hq.continuousOn (fun z hz => (hq' z hz).ne'))
  let a := -(|C|+1)
  obtain ⟨z,hz,hmax⟩ := (isCompact_closedBall (0:E) 1).exists_isMaxOn ⟨x,hx⟩
    (f:=fun y => u y + a * q y) (hu.add (continuousOn_const.mul hq.continuousOn))
  have hle : u x ≤ u z + a * q z := by simpa [hqx] using hmax hx
  have hi : z ∈ ball (0:E) 1 := by
    refine mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp hz) ?_)
    intro he
    have hz' : z ∈ A := ⟨he, hle.trans (add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg (by unfold a; exact neg_nonpos.mpr (by positivity)) (hn z)))⟩
    have h₁ := (div_le_iff₀ (hq' z hz')).mp
      ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC z hz'))
    have h₂ := mul_le_mul_of_nonneg_right (le_abs_self C) (hn z)
    unfold a at hle
    linarith [hq' z hz']
  apply hm a z hi
  filter_upwards [isOpen_ball.mem_nhds hi] with w hw using hmax (ball_subset_closedBall hw)

end Penalty

local notation "E" => (Fin n → ℂ)
local notation "IC" => 𝓘(ℂ, E)

private def defect (a : E) (i : Fin n) (z : E) : ℝ :=
  ∑ j, ‖z j - z i * a j‖ ^ 2

private theorem defect_nonneg (a : E) (i : Fin n) (z : E) : 0 ≤ defect a i z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem defect_eq (a : E) (i : Fin n) {z : E} (h : defect a i z = 0) :
    z = z i • a := by
  funext j
  have hh := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_:j ∈ Finset.univ) => sq_nonneg ‖z j - z i * a j‖)).mp h j (Finset.mem_univ _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hh))

private theorem defect_line {a : E} {i : Fin n} (hi : a i = 1) (z : ℂ) :
    defect a i (z • a) = 0 := by
  simp [defect,hi]

variable [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

/-- Restrict a strictly convex real test function to the inverse
image of a complex direction in a normalized holomorphic chart. -/
theorem line_comparison (ha : K.AtlasCompatible n) (hdim : m = 2*n)
    (c : OpenPartialHomeomorph X E) (hc : MDifferentiableOn IC IC c c.source)
    (hs : closedBall (0:E) 1 ⊆ c.target)
    {φ : X → ℝ} (hφ : ∀ z ∈ closedBall (0:E) 1,
      ContMDiffAt IR Iℝ ∞ φ (c.symm z) ∧ ∀ w : TangentSpace IR (c.symm z), w ≠ 0 →
        0 < D.hessian φ (c.symm z) w w)
    (a : E) (ha' : ‖a‖ = 1) (i : Fin n) (hi : a i = 1) :
    DiscComparison (fun z => φ (c.symm (z • a))) := by
  intro P hP b hb z hz
  let u := fun w : E => φ (c.symm w) - (P (w i)).re
  let q := defect a i
  have hq : Continuous q := by unfold q defect; fun_prop
  have hu : ContinuousOn u (closedBall (0:E) 1) := by
    intro w hw
    exact (((hφ w hw).1.continuousAt.comp (c.continuousAt_symm (hs hw))).sub
      (Complex.continuous_re.comp (hP.continuous.comp (continuous_apply i))).continuousAt).continuousWithinAt
  have hbd (w : E) (hw : w ∈ sphere (0:E) 1) (hqw : q w = 0) : u w ≤ b := by
    have he := defect_eq a i hqw
    have hn : ‖w i‖ = 1 := by
      have ht := (mem_sphere.mp hw)
      rw [dist_zero_right] at ht
      simpa [norm_smul,ha',ht] using congrArg norm he.symm
    have hh := hb (w i) (mem_sphere.mpr (by rwa [dist_zero_right]))
    change φ (c.symm (w i • a)) - (P (w i)).re ≤ b at hh
    rw [← he] at hh
    exact hh
  have hm (t : ℝ) (w : E) (hw : w ∈ ball (0:E) 1) :
      ¬ IsLocalMax (fun y => u y + t * q y) w := by
    intro hmax
    let F : X → ℂ := fun x => P (c x i)
    let H : Fin n → X → ℂ := fun j x => c x j - c x i * a j
    have hcoord (j : Fin n) : MDifferentiableOn IC 𝓘(ℂ,ℂ) (fun x => c x j) c.source := by
      let L : E →L[ℂ] ℂ := ContinuousLinearMap.proj j
      exact L.differentiable.mdifferentiable.comp_mdifferentiableOn hc
    have hF : MDifferentiableOn IC 𝓘(ℂ,ℂ) F c.source :=
      hP.mdifferentiable.comp_mdifferentiableOn (hcoord i)
    have hH (j : Fin n) : MDifferentiableOn IC 𝓘(ℂ,ℂ) (H j) c.source :=
      (hcoord j).sub ((hcoord i).mul mdifferentiableOn_const)
    have hs' := hs (ball_subset_closedBall hw)
    have hx := c.map_target hs'
    obtain ⟨hφ',hpos⟩ := hφ w (ball_subset_closedBall hw)
    apply no_max K ha hdim c.open_source hx hφ' hpos hF hH i (by simp [H,hi]) t
    have ht : ∀ᶠ y in 𝓝 (c.symm w), u (c y) + t * q (c y) ≤ u w + t * q w := by
      have h := c.continuousAt hx
      rw [ContinuousAt,c.right_inv hs'] at h
      exact h.eventually hmax
    filter_upwards [c.open_source.eventually_mem hx,ht] with y hy hy'
    simp only [u,q,defect,c.left_inv hy] at hy'
    simpa only [F,H,c.right_inv hs',neg_one_mul,sub_eq_add_neg,add_assoc] using hy'
  have hza : z • a ∈ closedBall (0:E) 1 := by
    rw [mem_closedBall,dist_zero_right,norm_smul,ha',mul_one]
    exact mem_closedBall_zero_iff.mp hz
  have hh := compare_zero_locus hu hq (defect_nonneg a i) hbd hm hza (defect_line hi z)
  simpa [u,hi] using hh

end KahlerRigidity.RealInverse
