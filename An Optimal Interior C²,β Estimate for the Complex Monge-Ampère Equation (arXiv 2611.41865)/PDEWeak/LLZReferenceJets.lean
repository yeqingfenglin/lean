import PDEWeak.LLZReferenceProfile

/-!
# Quantitative regularity of the corrected determinant

The corrected complex Hessian is a smooth function of a second-order
jet. For normalized input the jets lie in a fixed compact ball and
have Lipschitz constant one. The mean value theorem applied in jet
space gives the uniform estimates required of the reference density.
-/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 160000
open Metric Set InteriorCMA PshLines
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
open scoped ContDiff RealInnerProductSpace ComplexOrder
noncomputable section
namespace PDEWeak.LLZReference

abbrev Jet (n : ℕ) := ComplexModel n × ℝ × (ComplexModel n →L[ℝ] ℝ) × Bilinear n
variable {n : ℕ} {u : ComplexModel n → ℝ} {x : ComplexModel n}
local notation "X" => ComplexModel n

def jet (u : X → ℝ) (x : X) : Jet n :=
  (x, u x, fderiv ℝ u x, fderiv ℝ (fderiv ℝ u) x)

private def dgap (z : Jet n) (a : X) := fderiv ℝ q z.1 a - z.2.2.1 a

private def jetHessian (z : Jet n) (a b : X) : ℝ :=
  z.2.2.2 a b + (deriv (deriv ρ) (q z.1 - z.2.1) * dgap z a * dgap z b +
    deriv ρ (q z.1 - z.2.1) * (32 * ⟪a,b⟫ - z.2.2.2 a b))

private theorem jetHessian_eq (hu : ContDiffAt ℝ 2 u x) (a b : X) :
    jetHessian (jet u x) a b = realHessian (extension u) x a b := by
  rw [extension, realHessian_add hu (correction_smooth hu), correction,
    hessian_ρ (gap_smooth hu), gap_hessian hu, gap_deriv hu, gap_deriv hu]
  simp only [jetHessian, dgap, jet, gap, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg,
    realHessian_eq_fderiv]

private theorem jetHessian_smooth (a b : X) :
    ContDiff ℝ ∞ (fun z : Jet n => jetHessian z a b) := by
  have h₁ := (contDiff_infty_iff_deriv.mp ρ_smooth).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  have hq := q_smooth (n := n)
  have hdq := hq.fderiv_right (m := ∞) (by simp)
  have hd (a : X) : ContDiff ℝ ∞ (fun z : Jet n => dgap z a) := by
    unfold dgap
    exact ((hdq.comp contDiff_fst).clm_apply contDiff_const).sub
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).clm_apply contDiff_const)
  have hh : ContDiff ℝ ∞ (fun z : Jet n => z.2.2.2 a b) :=
    (((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).clm_apply
      contDiff_const).clm_apply contDiff_const)
  have hg : ContDiff ℝ ∞ (fun z : Jet n => q z.1 - z.2.1) :=
    (hq.comp contDiff_fst).sub (contDiff_fst.comp contDiff_snd)
  exact hh.add ((((h₂.comp hg).mul (hd a)).mul (hd b)).add
    ((h₁.comp hg).mul (contDiff_const.sub hh)))

private def jetMatrix (z : Jet n) : Herm n := fun j k =>
  ((jetHessian z (coordinateVector j) (coordinateVector k) +
    jetHessian z (Complex.I • coordinateVector j) (Complex.I • coordinateVector k) : ℝ) : ℂ) / 4 +
    Complex.I * ((jetHessian z (coordinateVector j) (Complex.I • coordinateVector k) -
      jetHessian z (Complex.I • coordinateVector j) (coordinateVector k) : ℝ) : ℂ) / 4

private theorem jetMatrix_eq (hu : ContDiffAt ℝ 2 u x) :
    jetMatrix (jet u x) = complexHessian (extension u) x := by
  ext j k : 1
  simp only [jetMatrix, complexHessian, jetHessian_eq hu]

private theorem jetMatrix_smooth (j k : Fin n) :
    ContDiff ℝ ∞ (fun z : Jet n => jetMatrix z j k) := by
  have h₁ := (jetHessian_smooth (coordinateVector j) (coordinateVector k)).add
    (jetHessian_smooth (Complex.I • coordinateVector j) (Complex.I • coordinateVector k))
  have h₂ := (jetHessian_smooth (coordinateVector j) (Complex.I • coordinateVector k)).sub
    (jetHessian_smooth (Complex.I • coordinateVector j) (coordinateVector k))
  exact ((Complex.ofRealCLM.contDiff.comp h₁).div_const _).add
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h₂)).div_const _)

private theorem jet_det_smooth (n : ℕ) :
    ContDiff ℝ 1 (fun z : Jet n => (jetMatrix z).det.re) := by
  refine Complex.reCLM.contDiff.comp (f := fun z : Jet n => (jetMatrix z).det) ?_
  simp only [Matrix.det_apply']
  apply ContDiff.sum
  exact fun σ _ => contDiff_const.mul (contDiff_prod fun i _ =>
    (jetMatrix_smooth (σ i) i).of_le (by simp))

private theorem uniform_lipschitz {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ C : ℝ, 0 < C ∧ (∀ x ∈ closedBall (0:E) 1, |f x| ≤ C) ∧
      ∀ x ∈ closedBall (0:E) 1, ∀ y ∈ closedBall (0:E) 1, |f y - f x| ≤ C * dist y x := by
  have hc := isCompact_closedBall (0:E) 1
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn
    (hf.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨max 1 (max A B), zero_lt_one.trans_le (le_max_left _ _), ?_, ?_⟩
  · intro x hx
    rw [← Real.norm_eq_abs]
    exact (hA _ hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  intro x hx y hy
  rw [← Real.norm_eq_abs, dist_eq_norm]
  exact (convex_closedBall 0 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable one_ne_zero z)
    (fun z hz => (hB _ hz).trans ((le_max_right _ _).trans (le_max_right _ _))) hx hy

theorem jet_bound (h : |u x| + ‖fderiv ℝ u x‖ + ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 1)
    (hx : x ∈ closedBall (0:X) 1) : jet u x ∈ closedBall 0 1 := by
  have hx' := mem_closedBall_zero_iff.mp hx
  refine (dist_zero_right (jet u x)).trans_le ?_
  simp only [jet, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  exact ⟨hx', by linarith [norm_nonneg (fderiv ℝ u x), norm_nonneg (fderiv ℝ (fderiv ℝ u) x)],
    by linarith [abs_nonneg (u x), norm_nonneg (fderiv ℝ (fderiv ℝ u) x)],
    by linarith [abs_nonneg (u x), norm_nonneg (fderiv ℝ u x)]⟩

theorem jet_lipschitz (hu : ∀ x ∈ closedBall (0:X) 1, ContDiffAt ℝ 2 u x)
    (hb : ∀ x ∈ closedBall (0:X) 1, |u x| + ‖fderiv ℝ u x‖ + ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 1)
    (hl : ∀ x ∈ closedBall (0:X) 1, ∀ y ∈ closedBall (0:X) 1,
      ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) x‖ ≤ dist y x) :
    ∀ x ∈ closedBall (0:X) 1, ∀ y ∈ closedBall (0:X) 1, dist (jet u y) (jet u x) ≤ dist y x := by
  intro x hx y hy
  have h₁ := (convex_closedBall (0:X) 1).norm_image_sub_le_of_norm_fderiv_le
    (C := 1) (fun z hz => (hu z hz).differentiableAt (by norm_num))
    (fun z hz => by linarith [hb z hz, abs_nonneg (u z), norm_nonneg (fderiv ℝ (fderiv ℝ u) z)]) hx hy
  have h₂ := (convex_closedBall (0:X) 1).norm_image_sub_le_of_norm_fderiv_le
    (C := 1) (fun z hz => ((hu z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    (fun z hz => by linarith [hb z hz, abs_nonneg (u z), norm_nonneg (fderiv ℝ u z)]) hx hy
  rw [one_mul, ← dist_eq_norm, ← dist_eq_norm] at h₁ h₂
  simp only [jet, Prod.dist_eq, max_le_iff]
  exact ⟨le_rfl, h₁, h₂, (dist_eq_norm (fderiv ℝ (fderiv ℝ u) y)
    (fderiv ℝ (fderiv ℝ u) x)).trans_le (hl x hx y hy)⟩

/-- The determinant bound and Lipschitz constant depend only on the dimension
after normalizing the input and its Lipschitz Hessian. -/
theorem normalized_bounds (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ComplexModel n → ℝ,
      (∀ x ∈ closedBall 0 1, ContDiffAt ℝ 2 u x) →
      (∀ x ∈ closedBall 0 1, |u x| + ‖fderiv ℝ u x‖ + ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 1) →
      (∀ x ∈ closedBall 0 1, ∀ y ∈ closedBall 0 1,
        ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) x‖ ≤ dist y x) →
      (∀ x ∈ closedBall 0 1, |(complexHessian (extension u) x).det.re| ≤ C) ∧
      ∀ x ∈ closedBall 0 1, ∀ y ∈ closedBall 0 1,
        |(complexHessian (extension u) y).det.re - (complexHessian (extension u) x).det.re| ≤
          C * dist y x := by
  obtain ⟨C,hC,hval,hLip⟩ := uniform_lipschitz (jet_det_smooth n)
  refine ⟨C,hC,?_⟩
  intro u hu hb hl
  have hj (x) (hx : x ∈ closedBall (0:ComplexModel n) 1) := jet_bound (hb x hx) hx
  constructor
  · intro x hx
    rw [← jetMatrix_eq (hu x hx)]
    exact hval _ (hj x hx)
  intro x hx y hy
  rw [← jetMatrix_eq (hu x hx), ← jetMatrix_eq (hu y hy)]
  exact (hLip _ (hj x hx) _ (hj y hy)).trans
    (mul_le_mul_of_nonneg_left (jet_lipschitz hu hb hl x hx y hy) hC.le)

end PDEWeak.LLZReference
