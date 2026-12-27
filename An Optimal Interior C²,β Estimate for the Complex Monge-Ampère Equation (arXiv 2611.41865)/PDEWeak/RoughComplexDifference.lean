import PDEWeak.RoughMatrixLp

/-!
# Weak complex Hessians of C² functions and differences

The same test functions work on both sides of a difference quotient.
In particular one may subtract a merely Sobolev potential from a C²
Green average before taking its complex Hessian.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
open Filter Metric Set MeasureTheory PshLines InteriorCMA InteriorCMA.Annuli
open scoped Topology ContDiff ComplexOrder ENNReal Matrix.Norms.Elementwise
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
noncomputable section
namespace PDEWeak.Rough
open RoughPoisson
variable {n : ℕ} {o : ComplexModel n} {u v f ψ : ComplexModel n → ℝ} {r R B t : ℝ}
  {U V : ComplexModel n → Herm n}
local notation "X" => ComplexModel n

theorem WeakComplexHessian.restrict (h : WeakComplexHessian o R u U) (hr : r ≤ R) :
    WeakComplexHessian o r u U :=
  fun i k ψ hψ ht => h i k ψ hψ (ht.trans (ball_subset_ball hr))

theorem classical_complex (h : ∀ x ∈ closedBall o r, ContDiffAt ℝ 2 u x) :
    WeakComplexHessian o r u (complexHessian u) := by
  have hw := W2p.of_classical h 2
  have hm (a b : X) :
      MemLp (fun x => fderiv ℝ (fderiv ℝ u) x a b) 2 (volume.restrict (ball o r)) := by
    apply memLp_on_ball
    intro x hx
    have hd : ContDiffAt ℝ 1 (fderiv ℝ u) x := (h x hx).fderiv_right (by norm_num)
    exact (((hd.continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).clm_apply continuousAt_const).continuousWithinAt
  intro i k φ hφ ht
  have he (a b c d : X) (s : ℝ) :
      (∫ y, component a b c d s u y * φ y) = ∫ y, u y * component a b c d s φ y := by
    have hh := component_pair hw.zero (classical_entry h a b) (classical_entry h c d)
      (hm a b) (hm c d) hφ ht s
    simpa only [component,realHessian_eq_fderiv] using hh
  simp only [real_entry,imag_entry]
  exact ⟨he _ _ _ _ 1,he _ _ _ _ (-1)⟩

private theorem int_component (hu : Continuous u) (hψ : ContDiff ℝ ∞ ψ)
    (ht : tsupport ψ ⊆ ball o r) (a b c d : X) (s : ℝ) :
    Integrable (fun y => u y * component a b c d s ψ y) volume := by
  have hs := contDiff_infty.mp hψ 2
  have hc : Continuous (component a b c d s ψ) :=
    ((continuous_realHessian hs a b).add
      (continuous_const.mul (continuous_realHessian hs c d))).div_const _
  apply (hu.mul hc).integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall o r)
    (Subset.trans ?_ (ht.trans ball_subset_closedBall))
  intro x hx
  by_contra hn
  exact hx (by simp [component,realHessian_eq_zero_of_notMem_tsupport hn])

private theorem int_proj (hU : MemLp U ⊤ (volume.restrict (ball o r)))
    (hψ : ContDiff ℝ ∞ ψ) (ht : tsupport ψ ⊆ ball o r)
    (i k : Fin n) {p : ℂ → ℝ} (hp : Continuous p) (hb : ∀ z, |p z| ≤ ‖z‖) :
    Integrable (fun y => p (U y i k) * ψ y) volume := by
  have hc : Continuous (fun A : Herm n => p (A i k)) :=
    hp.comp ((continuous_apply k).comp (continuous_apply i))
  have hm : MemLp (fun z => p (U z i k)) ⊤ (volume.restrict (ball o r)) := by
    apply hU.mono (hc.comp_aestronglyMeasurable hU.aestronglyMeasurable)
    filter_upwards with y
    rw [Real.norm_eq_abs]
    exact (hb _).trans (Matrix.norm_entry_le_entrywise_sup_norm _)
  exact test_integrable hm le_top hψ ht

theorem WeakComplexHessian.sub_div (hv : WeakComplexHessian o r v V)
    (hu : WeakComplexHessian o r u U) (hvc : Continuous v) (huc : Continuous u)
    (hV : MemLp V ⊤ (volume.restrict (ball o r))) (hU : MemLp U ⊤ (volume.restrict (ball o r)))
    (d : ℝ) : WeakComplexHessian o r (fun x => (v x-u x)/d)
      (fun x => d⁻¹ • (V x - U x)) := by
  intro i k φ hφ ht
  have iv {p : ℂ → ℝ} := int_proj hV hφ ht i k (p := p)
  have iu {p : ℂ → ℝ} := int_proj hU hφ ht i k (p := p)
  obtain ⟨hv₁,hv₂⟩ := hv i k φ hφ ht
  obtain ⟨hu₁,hu₂⟩ := hu i k φ hφ ht
  simp only [Matrix.smul_apply,Matrix.sub_apply,Complex.smul_re,Complex.smul_im,
    Complex.sub_re,Complex.sub_im,smul_eq_mul,← div_eq_inv_mul,div_mul_eq_mul_div,sub_mul,
    integral_div]
  constructor
  · rw [integral_sub (iv Complex.continuous_re Complex.abs_re_le_norm)
      (iu Complex.continuous_re Complex.abs_re_le_norm),hv₁,hu₁]
    simp only [real_entry]
    rw [integral_sub (int_component hvc hφ ht _ _ _ _ _) (int_component huc hφ ht _ _ _ _ _)]
  rw [integral_sub (iv Complex.continuous_im Complex.abs_im_le_norm)
    (iu Complex.continuous_im Complex.abs_im_le_norm),hv₂,hu₂]
  simp only [imag_entry]
  rw [integral_sub (int_component hvc hφ ht _ _ _ _ _) (int_component huc hφ ht _ _ _ _ _)]

end PDEWeak.Rough
