import KahlerRigidity.ExampleConnectionSharpness

/-!
# Rotational symmetry of the examples in Section 5

Rotate the first complex coordinate while keeping all Euclidean
coordinates fixed. Every arc, and hence every piecewise smooth walk,
retains its length. This proves the isometry statement for the
intrinsic metric, in the complex atlas of Proposition 5.1.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

open PoincareMT
open scoped Manifold Bundle Topology ContDiff ENNReal

namespace KahlerRigidity.ExampleMetric

section Paths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam : ℝ} {a : ℂ}

/-- Multiplication on the conformal line by a unit complex number
preserves the length of every arc. -/
theorem length_rotate (ha : ‖a‖ = 1) (u : ℝ → ℂ) (v : ℝ → E) (hu : ContDiff ℝ 1 u) :
    length lam (fun t => a * u t) v = length lam u v := by
  have he : speed lam (fun t => a * u t) v = speed lam u v := by
    funext t
    have ht := ((hu.differentiable one_ne_zero t).hasDerivAt.const_mul a).deriv
    simp only [speed,ht,norm_mul,ha,one_mul]
  rw [length,length,he]

theorem Walk.rotate (ha : ‖a‖ = 1) {x y : ℂ × E} {l : ℝ} (h : Walk lam x y l) :
    Walk lam (a*x.1,x.2) (a*y.1,y.2) l := by
  induction h with
  | arc u v hu hv =>
    rw [← length_rotate ha u v hu]
    exact Walk.arc _ v (contDiff_const.mul hu) hv
  | reverse _ ih => exact ih.reverse
  | join _ _ ih jh => exact ih.join jh

theorem pathDist_rotate (ha : ‖a‖ = 1) (x y : ℂ × E) :
    pathDist lam (a*x.1,x.2) (a*y.1,y.2) = pathDist lam x y := by
  refine le_antisymm (le_pathDist fun _ h => (h.rotate ha).dist_le) (le_pathDist ?_)
  intro l h
  have hne : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  have hi : ‖a⁻¹‖ = 1 := by rw [norm_inv,ha,inv_one]
  simpa only [inv_mul_cancel_left₀ hne] using (h.rotate hi).dist_le

end Paths

namespace ProductGeometry

variable {a : ℂ}

variable {n : ℕ} {σ : Type*} [Fintype σ]
    (e : RealModel n ≃L[ℝ] (Option σ → ℂ)) (lam : ℝ)

def rotateFirst (a : ℂ) (z : Option σ → ℂ) : Option σ → ℂ :=
  fun i => i.elim (a * z none) (fun j => z (some j))

omit [Fintype σ] in
theorem rotateFirst_comp (a b : ℂ) (z : Option σ → ℂ) :
    rotateFirst a (rotateFirst b z) = rotateFirst (a*b) z := by
  funext i
  cases i <;> simp [rotateFirst,mul_assoc]

omit [Fintype σ] in
@[simp] theorem rotateFirst_one (z : Option σ → ℂ) : rotateFirst 1 z = z := by
  funext i
  cases i <;> simp [rotateFirst]

theorem differentiable_rotateFirst (a : ℂ) :
    Differentiable ℂ (rotateFirst (σ := σ) a) := by
  apply differentiable_pi.mpr
  intro i
  cases i with
  | none => exact (differentiable_apply none).const_mul a
  | some j => exact differentiable_apply (some j)

def lineRotation (a : ℂ) (x : RealModel n) : RealModel n :=
  e.symm (rotateFirst a (e x))

omit [Fintype σ] in
theorem lineRotation_apply (a : ℂ) (x : RealModel n) :
    e (lineRotation e a x) = rotateFirst a (e x) := e.apply_symm_apply _

omit [Fintype σ] in
theorem lineRotation_comp (a b : ℂ) (x : RealModel n) :
    lineRotation e a (lineRotation e b x) = lineRotation e (a*b) x := by
  apply e.injective
  rw [lineRotation_apply,lineRotation_apply,lineRotation_apply,rotateFirst_comp]

omit [Fintype σ] in
@[simp] theorem lineRotation_one (x : RealModel n) : lineRotation e 1 x = x := by
  apply e.injective
  rw [lineRotation_apply,rotateFirst_one]

theorem splitCoordinates_rotation (a : ℂ) (x : RealModel n) :
    splitCoordinates e (lineRotation e a x) =
      (a * (splitCoordinates e x).1,(splitCoordinates e x).2) := by
  change (e (lineRotation e a x) none,WithLp.toLp 2 (fun i => e (lineRotation e a x) (some i))) = _
  rw [lineRotation_apply]
  rfl

theorem lineRotation_isometry (ha : ‖a‖ = 1) :
    letI : PseudoEMetricSpace (RealModel n) :=
      @PseudoMetricSpace.toPseudoEMetricSpace _ (metric e lam).toMetricSpace.toPseudoMetricSpace
    Isometry (lineRotation e a) := by
  let _ : PseudoEMetricSpace (RealModel n) :=
    @PseudoMetricSpace.toPseudoEMetricSpace _ (metric e lam).toMetricSpace.toPseudoMetricSpace
  intro x y
  change (metric e lam).edist (lineRotation e a x) (lineRotation e a y) = (metric e lam).edist x y
  rw [edist_eq_pathDist,edist_eq_pathDist,splitCoordinates_rotation,splitCoordinates_rotation,
    pathDist_rotate ha]

local notation "Iσ" => 𝓘(ℂ, Fin (Fintype.card σ + 1) → ℂ)

theorem lineRotation_holomorphic (a : ℂ) :
    letI := complexAtlas e
    MDifferentiable Iσ Iσ (lineRotation e a) := by
  let _ := complexAtlas e
  exact (chart_inverse e).comp
    ((mdifferentiable_iff_differentiable.mpr (differentiable_rotateFirst a)).comp (chart_forward e))

/-- The rotation through any real angle on the conformal factor is a
biholomorphic isometry of the whole product. -/
theorem rotational_symmetry (θ : ℝ) :
    letI : PseudoEMetricSpace (RealModel n) :=
      @PseudoMetricSpace.toPseudoEMetricSpace _ (metric e lam).toMetricSpace.toPseudoMetricSpace
    letI := complexAtlas e
    ∃ R : RealModel n ≃ᵢ RealModel n, MDifferentiable Iσ Iσ R ∧
      MDifferentiable Iσ Iσ R.symm ∧
      ∀ x, e (R x) none = Complex.exp (θ * Complex.I) * e x none ∧
        ∀ i, e (R x) (some i) = e x (some i) := by
  let a := Complex.exp (θ * Complex.I)
  have ha : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hn : a ≠ 0 := Complex.exp_ne_zero _
  let _ : PseudoEMetricSpace (RealModel n) :=
    @PseudoMetricSpace.toPseudoEMetricSpace _ (metric e lam).toMetricSpace.toPseudoMetricSpace
  let _ := complexAtlas e
  let R : RealModel n ≃ᵢ RealModel n := {
    toFun := lineRotation e a
    invFun := lineRotation e a⁻¹
    left_inv := fun x => by rw [lineRotation_comp,inv_mul_cancel₀ hn,lineRotation_one]
    right_inv := fun x => by rw [lineRotation_comp,mul_inv_cancel₀ hn,lineRotation_one]
    isometry_toFun := lineRotation_isometry e lam ha }
  refine ⟨R,lineRotation_holomorphic e a,lineRotation_holomorphic e a⁻¹,fun x => ?_⟩
  change e (lineRotation e a x) none = _ ∧ ∀ i, e (lineRotation e a x) (some i) = _
  rw [lineRotation_apply]
  exact ⟨rfl,fun _ => rfl⟩

end ProductGeometry
end KahlerRigidity.ExampleMetric
