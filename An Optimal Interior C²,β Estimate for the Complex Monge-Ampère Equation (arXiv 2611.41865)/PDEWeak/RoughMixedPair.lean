import PDEWeak.RoughSobolevLimit

/-!
# Testing the constant coefficient mixed trace

The real and imaginary parts of a complex Hessian entry are finite
linear combinations of second real directional derivatives. Pair these
one at a time with the test function. Compact support localizes both
integrals, so the potential needs only interior C² regularity.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Metric Set MeasureTheory PshLines InteriorCMA
open scoped ContDiff ComplexOrder
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
noncomputable section
namespace PDEWeak.RoughMixed

variable {n : ℕ} {o : ComplexModel n} {r : ℝ} {w φ : ComplexModel n → ℝ} {M : Herm n}
local notation "X" => ComplexModel n

/-- The differentiated test is continuous and its support does not grow. -/
theorem trace_test [NeZero n] (_hM : M.PosDef) (hφ : ContDiff ℝ ∞ φ) :
    Continuous (fun z => (M * complexHessian φ z).trace.re) ∧
      tsupport (fun z => (M * complexHessian φ z).trace.re) ⊆ tsupport φ := by
  have hc : Continuous (complexHessian φ) := continuous_iff_continuousAt.mpr
    fun _ => hessian_continuous_at (contDiff_infty.mp hφ 2).contDiffAt
  refine ⟨Complex.continuous_re.comp ((continuous_const.matrix_mul hc).matrix_trace),
    closure_minimal ?_ (isClosed_tsupport _)⟩
  intro x hx
  by_contra hn
  have he : complexHessian φ x = 0 := by
    ext i j : 1
    simp [complexHessian,realHessian_eq_zero_of_notMem_tsupport hn]
  exact hx (by simp [he])

private theorem int_product {f g : X → ℝ} (hf : ContinuousOn f (ball o r))
    (hg : Continuous g) (ht : tsupport g ⊆ ball o r) :
    Integrable (fun x => f x * g x) volume := by
  have hc : IsCompact (tsupport g) := (isCompact_closedBall o r).of_isClosed_subset
    isClosed_closure (ht.trans ball_subset_closedBall)
  apply (((hf.mono ht).mul hg.continuousOn).integrableOn_compact hc).integrable_of_forall_notMem_eq_zero
  intro x hx
  rw [Pi.mul_apply,image_eq_zero_of_notMem_tsupport hx,mul_zero]

private structure Paired (w φ : X → ℝ) (T : (X → ℝ) → X → ℝ) : Prop where
  left : Integrable (fun z => T w z * φ z) volume
  right : Integrable (fun z => w z * T φ z) volume
  eq : (∫ z, T w z * φ z) = ∫ z, w z * T φ z

variable {S T : (ComplexModel n → ℝ) → ComplexModel n → ℝ}

private theorem Paired.add (hs : Paired w φ S) (ht : Paired w φ T) :
    Paired w φ (fun f z => S f z + T f z) := by
  constructor
  · simp only [add_mul]
    exact hs.left.add ht.left
  · simp only [mul_add]
    exact hs.right.add ht.right
  · simp only [add_mul,mul_add]
    rw [integral_add hs.left ht.left,integral_add hs.right ht.right,hs.eq,ht.eq]

private theorem Paired.sub (hs : Paired w φ S) (ht : Paired w φ T) :
    Paired w φ (fun f z => S f z - T f z) := by
  constructor
  · simp only [sub_mul]
    exact hs.left.sub ht.left
  · simp only [mul_sub]
    exact hs.right.sub ht.right
  · simp only [sub_mul,mul_sub]
    rw [integral_sub hs.left ht.left,integral_sub hs.right ht.right,hs.eq,ht.eq]

private theorem Paired.mul (ht : Paired w φ T) (c : ℝ) :
    Paired w φ (fun f z => c * T f z) := by
  constructor
  · simp only [mul_assoc]
    exact ht.left.const_mul c
  · simp only [mul_left_comm _ c]
    exact ht.right.const_mul c
  · simp only [mul_assoc,mul_left_comm _ c,integral_const_mul,ht.eq]

private theorem Paired.div (ht : Paired w φ T) (c : ℝ) :
    Paired w φ (fun f z => T f z / c) := by
  simpa only [← div_eq_inv_mul] using ht.mul c⁻¹

private theorem Paired.sum {ι : Type} [Fintype ι] {U : ι → (X → ℝ) → X → ℝ}
    (h : ∀ i, Paired w φ (U i)) : Paired w φ (fun f z => ∑ i, U i f z) := by
  constructor
  · simp only [Finset.sum_mul]
    exact integrable_finsetSum _ (fun i _ => (h i).left)
  · simp only [Finset.mul_sum]
    exact integrable_finsetSum _ (fun i _ => (h i).right)
  · simp only [Finset.sum_mul,Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => (h i).left),
      integral_finsetSum _ (fun i _ => (h i).right)]
    exact Finset.sum_congr rfl (fun i _ => (h i).eq)

private theorem paired_real (hw : ContDiffOn ℝ 2 w (ball o r)) (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ ball o r) (a b : X) :
    Paired w φ (fun v z => realHessian v z a b) := by
  constructor
  · apply int_product _ hφ.continuous hs
    simp_rw [realHessian_eq_fderiv]
    intro x hx
    have hd : ContDiffAt ℝ 1 (fderiv ℝ w) x :=
      (hw.contDiffAt (isOpen_ball.mem_nhds hx)).fderiv_right (by norm_num)
    exact (((hd.continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).clm_apply continuousAt_const).continuousWithinAt
  · exact int_product hw.continuousOn (continuous_realHessian (contDiff_infty.mp hφ 2) a b)
      ((tsupport_realHessian_subset _ a b).trans hs)
  · simpa only [realHessian_eq_fderiv] using RoughPoisson.Entry.of_contDiffOn hw a b φ hφ hs

/-- Twice integrating by parts moves the mixed trace to the test function.
The compactly supported products are integrable on the whole space. -/
theorem trace_pair [NeZero n] (_hM : M.PosDef) (hw : ContDiffOn ℝ 2 w (ball o r))
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ ball o r) :
    Integrable (fun z => (M * complexHessian w z).trace.re * φ z) volume ∧
      Integrable (fun z => w z * (M * complexHessian φ z).trace.re) volume ∧
      (∫ z, (M * complexHessian w z).trace.re * φ z) =
        ∫ z, w z * (M * complexHessian φ z).trace.re := by
  have h := paired_real hw hφ hs
  have hr (i j : Fin n) : Paired w φ (fun v z => (complexHessian v z i j).re) := by
    simp [complexHessian,Complex.div_ofNat_re]
    exact ((h _ _).add (h _ _)).div 4
  have hi (i j : Fin n) : Paired w φ (fun v z => (complexHessian v z i j).im) := by
    simp [complexHessian,Complex.div_ofNat_im]
    exact ((h _ _).sub (h _ _)).div 4
  have he : Paired w φ (fun v z => (M * complexHessian v z).trace.re) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum,Complex.mul_re]
    apply Paired.sum
    intro i
    apply Paired.sum
    intro j
    exact ((hr j i).mul (M i j).re).sub ((hi j i).mul (M i j).im)
  exact ⟨he.left,he.right,he.eq⟩

end PDEWeak.RoughMixed
