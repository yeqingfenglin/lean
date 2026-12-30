import KahlerRigidity.RealInverseContact
import PoincareLib.Geometry.Riemannian.ScalarOperators.Hessian.Chart
import PoincareLib.Geometry.Riemannian.Coordinates.Exponential.Jacobi.Coefficients

/-!
# Strictly convex local test functions

On a small real chart around any point a fixed quadratic perturbation
of every linear functional of norm at most one has positive Hessian.
The constant and the neighborhood are uniform in the functional.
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

local notation "V" => EuclideanSpace ℝ (Fin m)

section Euclidean

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private def test (a : W) (C : ℝ) (L : W →L[ℝ] ℝ) (x : W) :=
  L (x-a) + C * ‖x-a‖^2

private theorem test_diff (a : W) (C : ℝ) (L : W →L[ℝ] ℝ) :
    ContDiff ℝ ∞ (test a C L) :=
  (L.contDiff.comp (contDiff_id.sub contDiff_const)).add
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))

private theorem test_deriv (a : W) (C : ℝ) (L : W →L[ℝ] ℝ) :
    fderiv ℝ (test a C L) = fun x => L + (2*C) • innerSL ℝ (x-a) := by
  funext x
  have hd := (hasFDerivAt_id (𝕜:=ℝ) x).sub_const a
  have h₁ := L.hasFDerivAt.comp x hd
  have h₂ := hd.norm_sq.const_mul C
  change fderiv ℝ (fun y => (L ∘ (fun z => id z - a)) y + C * ‖id y-a‖^2) x = _
  refine (h₁.add h₂).fderiv.trans ?_
  ext v
  simp [two_smul]
  ring

private theorem test_hess (a : W) (C : ℝ) (L : W →L[ℝ] ℝ) (x v : W) :
    fderiv ℝ (fderiv ℝ (test a C L)) x v v = 2*C*‖v‖^2 := by
  let A : W →L[ℝ] W →L[ℝ] ℝ := innerSL ℝ
  have hd := (hasFDerivAt_id (𝕜:=ℝ) x).sub_const a
  have h := ((A.hasFDerivAt.comp x hd).const_smul (2*C)).const_add L
  rw [test_deriv]
  erw [h.fderiv]
  simp [A]
  exact Or.inl (real_inner_self_eq_norm_sq v)

private theorem test_positive {a x : W} {C : ℝ} {L : W →L[ℝ] ℝ}
    {Γ : W →L[ℝ] W →L[ℝ] W} (hL : ‖L‖ ≤ 1) (hΓ : ‖Γ‖ < C)
    (hx : 2*C*‖x-a‖ ≤ 1) {v : W} (hv : v ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (test a C L)) x v v -
      fderiv ℝ (test a C L) x (Γ v v) := by
  have hC := (norm_nonneg Γ).trans hΓ.le
  have hG : ‖Γ v v‖ < C*‖v‖^2 := by
    apply lt_of_le_of_lt (Γ.le_opNorm₂ v v)
    rw [mul_assoc,← sq]
    exact mul_lt_mul_of_pos_right hΓ (by positivity)
  rw [sub_pos,test_hess,test_deriv,add_apply,
    smul_apply,smul_eq_mul,innerSL_apply_apply]
  have h₁ : L (Γ v v) ≤ ‖Γ v v‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, one_mul] using
      (L.le_opNorm (Γ v v)).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _)))
  have h₂ : 2*C*inner ℝ (x-a) (Γ v v) ≤ ‖Γ v v‖ := calc
    _ ≤ 2*C*(‖x-a‖*‖Γ v v‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by positivity)
    _ = 2*C*‖x-a‖*‖Γ v v‖ := by ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hx (norm_nonneg (Γ v v))
  linarith

end Euclidean

/-- The estimate is local on the source, independently of the complex atlas. -/
theorem real_barriers (D : LeviCivitaData g) (p : X) :
    let d := extChartAt IR p
    let T := fun y : X => d y - d p
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 p, ContinuousAt T y ∧
      ∀ L : V →L[ℝ] ℝ, ‖L‖ ≤ 1 →
        let φ := fun x => L (T x) + C * ‖T x‖^2
        ContMDiffAt IR Iℝ ∞ φ y ∧
        ∀ w : TangentSpace IR y, w ≠ 0 → 0 < D.hessian φ y w w := by
  intro d T
  let a := d p
  let Γ := CoordinateExponential.christoffelBilinear (g.pullbackCoefficients d.symm)
  let C := ‖Γ a‖ + 1
  have ha : a ∈ d.target := mem_extChartAt_target p
  have hΓ : ContinuousAt Γ a :=
    (CoordinateExponential.contDiffAt_christoffelBilinear
      ((g.contDiffOn_chartCoefficients p).contDiffAt (extChartAt_target_mem_nhds' ha))
      (g.isInvertible_chartCoefficients p ha)).continuousAt
  have hΓ' : ∀ᶠ z in 𝓝 a, ‖Γ z‖ < C :=
    ((continuous_norm (E:=V →L[ℝ] V →L[ℝ] V)).continuousAt.comp hΓ).eventually_lt
      continuousAt_const (by exact lt_add_one _)
  have hsmall : ∀ᶠ z in 𝓝 a, 2*C*‖z-a‖ < 1 :=
    (continuousAt_const.mul (continuousAt_id.sub continuousAt_const).norm).eventually_lt
      continuousAt_const (by simp [a])
  have hda : ContinuousAt d p := continuousAt_extChartAt p
  refine ⟨C, by unfold C; positivity, ?_⟩
  filter_upwards [extChartAt_source_mem_nhds (I:=IR) p, hda.eventually (hΓ'.and hsmall)]
    with y hy hbound
  obtain ⟨z,hz,rfl⟩ : ∃ z ∈ d.target, d.symm z = y := ⟨d y,d.map_source hy,d.left_inv hy⟩
  rw [d.right_inv hz] at hbound
  have hd : ContMDiffAt IR IR ∞ d (d.symm z) := contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hy)
  refine ⟨hd.continuousAt.sub continuousAt_const, ?_⟩
  intro L hL φ
  have hφ : ContMDiffAt IR Iℝ ∞ φ (d.symm z) :=
    (test_diff a C L).contDiffAt.contMDiffAt.comp _ hd
  refine ⟨hφ, ?_⟩
  intro w hw
  have hi : (mfderiv IR IR d.symm z).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hz
  obtain ⟨v,rfl⟩ := hi.surjective w
  have hv : v ≠ 0 := by rintro rfl; simp at hw
  have he : φ ∘ d.symm =ᶠ[𝓝 z] test a C L := by
    filter_upwards [extChartAt_target_mem_nhds' hz] with x hx
    simp [Function.comp_apply,φ,T,d.right_inv hx,test,a]
  rw [D.hessian_in_chart p hz hφ v v, he.fderiv.fderiv_eq,he.fderiv_eq]
  exact test_positive hL hbound.1 hbound.2.le hv

end KahlerRigidity.RealInverse
