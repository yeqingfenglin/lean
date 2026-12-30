import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A coordinate Piola identity

A smooth coordinate map pulls the contraction of a constant volume
form back to a closed form. Its coefficients are the signed cofactors.
This version does not require invertibility of the differential.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff

namespace KahlerRigidity.AtlasInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}

variable (b : Module.Basis (Fin (m+1)) ℝ E)

/-- The real volume form associated to a basis, with no choice of
inner product on the coordinate space. -/
def vol : E [⋀^Fin (m+1)]→L[ℝ] ℝ where
  toContinuousMultilinearMap := {
    toMultilinearMap := b.det.toMultilinearMap
    cont := by
      change Continuous (fun v => b.det v)
      simp only [Module.Basis.det_apply]
      exact b.continuous_toMatrix.matrix_det }
  map_eq_zero_of_eq' := fun v i j h h' => b.det.map_eq_zero_of_eq v h h'

def minor (F : E → E) (v : E) (i : Fin (m+1)) (x : E) : ℝ :=
  (((vol b).curryLeft v).compContinuousLinearMap (fderiv ℝ F x)) (i.removeNth b)

def cofactor (F : E → E) (v : E) (i : Fin (m+1)) (x : E) : ℝ :=
  ((-1:ℤ)^i.val) • minor b F v i x

def adjugate (F : E → E) (x v : E) : E :=
  ∑ i, cofactor b F v i x • b i

omit [FiniteDimensional ℝ E] in
theorem cofactor_eq (F : E → E) (x v : E) (i : Fin (m+1)) :
    cofactor b F v i x = b.det (update (fderiv ℝ F x ∘ b) i v) := by
  have h := (vol b).map_insertNth i v (i.removeNth (fderiv ℝ F x ∘ b))
  rw [Fin.insertNth_removeNth] at h
  exact h.symm

omit [FiniteDimensional ℝ E] in
theorem cofactor_apply (F : E → E) (x u : E) (i : Fin (m+1)) :
    cofactor b F (fderiv ℝ F x u) i x = (fderiv ℝ F x).det * b.repr u i := by
  let A := fderiv ℝ F x
  rw [cofactor_eq,show update (A ∘ b) i (A u) = (A : E →ₗ[ℝ] E) ∘ update b i u by
    funext j; by_cases h : j = i <;> simp [h]]
  rw [b.det_comp]
  congr 1
  calc
    b.det (update b i u) = b.det (update b i (∑ j, b.repr u j • b j)) := by rw [b.sum_repr]
    _ = b.repr u i := by
      rw [AlternatingMap.map_update_sum,Finset.sum_eq_single i]
      · rw [AlternatingMap.map_update_smul,update_eq_self_iff.mpr rfl,b.det_self,smul_eq_mul,mul_one]
      · intro j _ hji
        rw [AlternatingMap.map_update_smul]
        have h := b.det.map_eq_zero_of_eq (update b i (b j)) (i:=i) (j:=j)
          (by simp [hji]) hji.symm
        rw [h,smul_zero]
      simp

omit [FiniteDimensional ℝ E] in
theorem adjugate_apply (F : E → E) (x u : E) :
    adjugate b F x (fderiv ℝ F x u) = (fderiv ℝ F x).det • u := by
  simp only [adjugate,cofactor_apply,mul_smul,← Finset.smul_sum,b.sum_repr]

omit [FiniteDimensional ℝ E] in
theorem smooth_cofactor {F : E → E} {x : E} (hF : ContDiffAt ℝ ∞ F x)
    (v : E) (i : Fin (m+1)) : ContDiffAt ℝ ∞ (cofactor b F v i) x := by
  have h : ContDiffAt ℝ ∞ (fderiv ℝ F) x := hF.fderiv_right (by simp)
  have hm : ContDiffAt ℝ ∞ (minor b F v i) x :=
    ((vol b).curryLeft v).toContinuousMultilinearMap.contDiff.contDiffAt.comp x
      (contDiffAt_pi.mpr (fun _ => h.clm_apply contDiffAt_const))
  exact hm.const_smul ((-1:ℤ)^i.val)

omit [FiniteDimensional ℝ E] in
theorem piola {F : E → E} {x : E} (hF : ContDiffAt ℝ ∞ F x) (v : E) :
    ∑ i, fderiv ℝ (cofactor b F v i) x (b i) = 0 := by
  let α₀ := (vol b).curryLeft v
  let P := fun y => α₀.compContinuousLinearMap (fderiv ℝ F y)
  have hd : DifferentiableAt ℝ P x :=
    (differentiableAt_const α₀).continuousAlternatingMapCompContinuousLinearMap
      ((hF.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp))
  have hp : extDeriv P x = 0 := by
    rw [show P = (fun y => ((fun _ : E => α₀) (F y)).compContinuousLinearMap (fderiv ℝ F y)) from rfl,
      extDeriv_pullback (differentiableAt_const α₀) hF (by simp; norm_cast)]
    ext w
    simp [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  have h := extDeriv_apply hd b
  rw [hp,show (0 : E [⋀^Fin (m+1)]→L[ℝ] ℝ) b = 0 from rfl] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  change fderiv ℝ (fun y => ((-1:ℤ)^i.val) • minor b F v i y) x (b i) =
    ((-1:ℤ)^i.val) • fderiv ℝ (minor b F v i) x (b i)
  have hd' : DifferentiableAt ℝ (minor b F v i) x :=
    hd.continuousAlternatingMap_apply_const _
  exact congrArg (fun g : E →L[ℝ] ℝ => g (b i)) (fderiv_const_smul hd' ((-1:ℤ)^i.val))

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
private theorem derivative_integrable {φ : E → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (v : E) :
    Integrable (fun x => fderiv ℝ φ x v) μ :=
  ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hs.fderiv_apply ℝ v)

private theorem integral_derivative {φ : E → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (v : E) :
    (∫ x, fderiv ℝ φ x v ∂μ) = 0 := by
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (f:=fun _ => (1:ℝ)) (v:=v) (g:=φ) (μ:=μ)
    (by simp) (by simpa using derivative_integrable (μ:=μ) hφ hs v)
    (by simpa using hφ.continuous.integrable_of_hasCompactSupport (μ:=μ) hs)
    (fun _ _ => differentiableAt_const _) (fun x _ => hφ.differentiable (by simp) x)
  simpa using h

/-- Distributional Piola identity for a compactly supported test
function. The map only has to be smooth near its support. -/
theorem piola_integral {F : E → E} {φ : E → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hF : ∀ x ∈ tsupport φ, ContDiffAt ℝ ∞ F x) (v : E) :
    (∫ x, fderiv ℝ φ x (adjugate b F x v) ∂μ) = 0 := by
  let u (i : Fin (m+1)) := cofactor b F v i • φ
  have hu (i : Fin (m+1)) : ContDiff ℝ ∞ (u i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact (smooth_cofactor b (hF x hx) v i).smul hφ.contDiffAt
    refine (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [u,hy]
  have hs' (i : Fin (m+1)) : HasCompactSupport (u i) := hs.smul_left
  have he (x : E) :
      fderiv ℝ φ x (adjugate b F x v) = ∑ i, fderiv ℝ (u i) x (b i) := by
    by_cases hx : x ∈ tsupport φ
    · have hi (i : Fin (m+1)) : fderiv ℝ (u i) x (b i) =
          cofactor b F v i x • fderiv ℝ φ x (b i) +
          fderiv ℝ (cofactor b F v i) x (b i) • φ x := by
        unfold u
        rw [fderiv_smul ((smooth_cofactor b (hF x hx) v i).differentiableAt (by simp))
          (hφ.differentiable (by simp) x)]
        rfl
      simp_rw [hi]
      rw [Finset.sum_add_distrib,← Finset.sum_smul,piola b (hF x hx) v,zero_smul,add_zero]
      simp [adjugate,map_sum]
    have hz (i : Fin (m+1)) : u i =ᶠ[𝓝 x] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [u,hy]
    simp [fderiv_of_notMem_tsupport ℝ hx,fun i =>
      fderiv_of_notMem_tsupport ℝ (notMem_tsupport_iff_eventuallyEq.mpr (hz i))]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => derivative_integrable (hu i) (hs' i) (b i))]
  exact Finset.sum_eq_zero fun i _ => integral_derivative (hu i) (hs' i) _

end KahlerRigidity.AtlasInverse
