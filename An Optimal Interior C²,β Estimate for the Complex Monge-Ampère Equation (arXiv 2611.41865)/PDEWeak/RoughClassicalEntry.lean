import PDEWeak.RoughSobolev
import PDEWeak.RoughMatrix
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Classical representatives of the weak Hessian

Local Sobolev regularity with the actual Fréchet derivatives gives
directional distributional identities on every smaller ball. Combining
the four real derivatives in a complex entry identifies the matrix in L².
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open MeasureTheory Metric Set PshLines InteriorCMA
open scoped ContDiff ENNReal Matrix.Norms.Elementwise
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
noncomputable section
namespace PDEWeak.RoughSobolev.LocalW2p
open RoughPoisson Rough
variable {n : ℕ} {o : ComplexModel n} {u : ComplexModel n → ℝ} {r : ℝ}
local notation "X" => ComplexModel n
local notation "μ" => volume.restrict (ball o r)

private theorem eval_memLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : X → E} (L : E →L[ℝ] ℝ) (h : MemLp g 2 (volume.restrict (closedBall o r))) :
    MemLp (fun z => L (g z)) 2 μ :=
  (L.comp_memLp' h).mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl)

/-- Pair a real Hessian entry with a test supported in a smaller ball.
Only the smooth test needs the symmetry of its second derivative. -/
theorem actual_entry (h : LocalW2p (ball o 2) u 2) (hr : r < 2) (a b : X) :
    Entry o r u a b (fun z => fderiv ℝ (fderiv ℝ u) z a b) ∧
      MemLp (fun z => fderiv ℝ (fderiv ℝ u) z a b) 2 μ := by
  constructor
  · intro ψ hψ ht
    have hs := ht.trans (ball_subset_ball hr.le)
    have hc : HasCompactSupport ψ := (isCompact_closedBall o r).of_isClosed_subset
      isClosed_closure (ht.trans ball_subset_closedBall)
    have eq (z : X) : fderiv ℝ (fderiv ℝ ψ) z b a = fderiv ℝ (fderiv ℝ ψ) z a b :=
      (contDiff_infty.mp hψ 2).contDiffAt.isSymmSndFDerivAt (by simp) b a
    have hi := h.integral_hessian a b hψ hc hs
    have ht' := (support_second ψ a b).trans hs
    simp only [eq,mul_comm (ψ _),mul_comm _ (u _)] at hi
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport (mt (@hs z) hz),mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
        have hz' := image_eq_zero_of_notMem_tsupport (mt (@ht' z) hz)
        rw [hz',mul_zero])] at hi
    exact hi
  let L : (X →L[ℝ] X →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ b).comp (ContinuousLinearMap.apply ℝ (X →L[ℝ] ℝ) a)
  exact eval_memLp (g := fderiv ℝ (fderiv ℝ u)) L
    (h.mem _ (isCompact_closedBall o r) (closedBall_subset_ball hr)).2.2

/-- The pointwise complex Hessian represents the weak matrix on any
strictly smaller ball, with square integrability of the whole matrix. -/
theorem complex_entry (h : LocalW2p (ball o 2) u 2) (hr : r < 2) :
    WeakComplexHessian o r u (complexHessian u) ∧ MemLp (complexHessian u) 2 μ := by
  have hu : MemLp u 2 μ :=
    (h.mem _ (isCompact_closedBall o r) (closedBall_subset_ball hr)).1.mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)
  have he := h.actual_entry hr
  constructor
  · intro i j ψ hψ ht
    have hp (a b c d : X) (s : ℝ) :
        (∫ z, component a b c d s u z * ψ z) = ∫ z, u z * component a b c d s ψ z := by
      simpa only [component,realHessian_eq_fderiv] using component_pair hu (he a b).1
        (he c d).1 (he a b).2 (he c d).2 hψ ht s
    simp only [real_entry,imag_entry]
    exact ⟨hp _ _ _ _ 1,hp _ _ _ _ (-1)⟩
  have hm (a b c d : X) (s : ℝ) : MemLp (component a b c d s u) 2 μ := by
    unfold component
    simp only [realHessian_eq_fderiv,div_eq_mul_inv]
    exact ((he a b).2.add ((he c d).2.const_mul s)).mul_const _
  change MemLp (fun z (i j : Fin n) => complexHessian u z i j) 2 μ
  refine MemLp.of_eval fun i => MemLp.of_eval fun j => memLp_re_im_iff.mp ?_
  change MemLp (fun z => (complexHessian u z i j).re) 2 μ ∧
    MemLp (fun z => (complexHessian u z i j).im) 2 μ
  simp only [real_entry,imag_entry]
  exact ⟨hm _ _ _ _ 1,hm _ _ _ _ (-1)⟩

end PDEWeak.RoughSobolev.LocalW2p
