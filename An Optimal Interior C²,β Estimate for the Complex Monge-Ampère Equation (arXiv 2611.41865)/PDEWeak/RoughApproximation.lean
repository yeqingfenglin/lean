import PDEWeak.RoughHessian
import PDEWeak.RoughCofactor
import PDEWeak.RoughConvergence
import PDEWeak.ClassicalCoordinates

/-!
# Approximation on the ball used for weak Harnack

In the smooth identity a vanishing positive multiple of the identity is
added to the complex Hessian defining the cofactor. No uniform lower bound
for the approximating determinants is required.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
open MeasureTheory Metric Filter Set InnerProductSpace
open KEBall (E complexCoordinates)
open scoped ContDiff Gradient Topology ComplexOrder Matrix.Norms.Elementwise MatrixOrder
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian complexHessian_add complexHessian_smul
  complexHessian_norm_sq)
open InteriorCMA
noncomputable section
namespace PDEWeak.Rough

variable {n : ℕ} {o z : ComplexModel n} {u f : ComplexModel n → ℝ} {B R : ℝ}
  {v : ℕ → ComplexModel n → ℝ} {U : ComplexModel n → Herm n}
local notation "X" => ComplexModel n
local notation "e" => complexCoordinates n

theorem ae_coordinates {P : X → Prop} (h : ∀ᵐ z ∂volume.restrict (ball o R), P z) :
    ∀ᵐ x ∂volume.restrict (ball ((e).symm o) R), P (e x) := by
  have hp := (e).measurePreserving.restrict_preimage
    (show MeasurableSet (ball o R) from measurableSet_ball)
  rw [LinearIsometryEquiv.preimage_ball] at hp
  exact hp.quasiMeasurePreserving.ae h

theorem mem_coordinates {x : E n} (hx : x ∈ closedBall ((e).symm o) R) :
    e x ∈ closedBall o R := by
  change x ∈ e ⁻¹' closedBall o R
  rwa [LinearIsometryEquiv.preimage_closedBall]

theorem BoundedLimit.coordinates {V : Type*} [MetricSpace V]
    {F : ℕ → X → V} {g : X → V} (h : BoundedLimit o R F g) :
    BoundedLimit ((e).symm o) R (fun j => F j ∘ e) (g ∘ e) := by
  obtain ⟨S,hS,hF⟩ := h.bounded
  refine ⟨fun j => (h.cont j).comp (e).continuous.continuousOn
    (fun _ hx => mem_coordinates hx), ⟨S,hS,?_⟩,ae_coordinates h.limit⟩
  filter_upwards [hF] with j hj x hx using hj (mem_coordinates hx)

theorem hessian_coordinates {x : E n} (hu : ContDiffAt ℝ 2 u (e x)) :
    KEBall.complexHessian (u ∘ e) x = complexHessian u (e x) := by
  have hv : ContDiffAt ℝ 2 (u ∘ e) x :=
    hu.comp x (e).toContinuousLinearEquiv.contDiff.contDiffAt
  rw [← complexHessian_coordinates_two hv]
  simp only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply]

/-- Smooth approximations of the same potential and the identified
determinant on a given ball. -/
structure Approximation (o : X) (u f : X → ℝ) (B : ℝ)
    (v : ℕ → X → ℝ) (U : X → Herm n) (r : ℝ) : Prop where
  smooth : ∀ j, ContDiff ℝ ∞ (v j)
  positive : ∀ j, ∀ z ∈ closedBall o r, (complexHessian (v j) z).PosSemidef
  first : BoundedLimit o r (fun j => fderiv ℝ (v j)) (fderiv ℝ u)
  second : BoundedLimit o r (fun j => complexHessian (v j)) U
  values : ∀ᵐ z ∂volume.restrict (ball o r),
    (U z).PosSemidef ∧ (U z).trace.re ≤ B ∧ (U z).det.re = f z

theorem exists_approximation [NeZero n] (hs : BTSolution (interiorBall o) u f) (hu : Continuous u)
    (hc : ContDiffOn ℝ 1 u (ball o 2)) (hB : 0 < B) (hΔ : LaplacianDensity o (3/2) u B) :
    ∃ v U, Approximation o u f B v U (5/4) := by
  obtain ⟨v,U,hv,hp,hd,hlim⟩ := hs.rough_hessian hu hc hB hΔ
  have hi : closedBall o (5/4) ⊆ ball o (11/8) := closedBall_subset_ball (by norm_num)
  have hlim' := ae_mono (Measure.restrict_mono (ball_subset_closedBall.trans hi) le_rfl) hlim
  refine ⟨v,U,hv,fun j z hz => (hp j z (hi hz)).1, ?_, ?_, ?_⟩
  · apply BoundedLimit.uniform (hd.mono hi)
    · exact fun j => ((hv j).continuous_fderiv (by simp)).continuousOn
    exact fun z hz => ((hc.contDiffAt (isOpen_ball.mem_nhds
      (closedBall_subset_ball (by norm_num) hz))).continuousAt_fderiv one_ne_zero).continuousWithinAt
  · refine ⟨fun j z _ => (hessian_continuous_at
      (((hv j).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffAt)).continuousWithinAt,
      ⟨closedBall 0 B,isCompact_closedBall _ _,?_⟩,?_⟩
    · filter_upwards with j z hz
      have h := hp j z (hi hz)
      exact mem_closedBall_zero_iff.mpr (norm_of_trace h.1 h.2)
    filter_upwards [hlim'] with z hz using hz.1
  filter_upwards [hlim'] with z hz using hz.2

namespace Approximation

def strict (v : ℕ → X → ℝ) (j : ℕ) :=
  (v j + (1/2 : ℝ)^j • (fun z : X => ‖z‖^2)) ∘ e

theorem strict_smooth (h : Approximation o u f B v U R) (j : ℕ) :
    ContDiff ℝ ∞ (strict v j) :=
  ((h.smooth j).add ((contDiff_norm_sq ℝ).const_smul ((1/2:ℝ)^j))).comp
    (e).toContinuousLinearEquiv.contDiff

theorem strict_hessian (h : Approximation o u f B v U R) (j : ℕ) (x : E n) :
    KEBall.complexHessian (strict v j) x =
      complexHessian (v j) (e x) + (1/2 : ℝ)^j • (1 : Herm n) := by
  have hv : ContDiffAt ℝ 2 (v j) (e x) := ((h.smooth j).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffAt
  have hq : ContDiffAt ℝ 2 (fun z : X => ‖z‖^2) (e x) := (contDiff_norm_sq ℝ).contDiffAt
  have hq' : ContDiffAt ℝ 2 ((1/2 : ℝ)^j • (fun z : X => ‖z‖^2)) (e x) :=
    hq.const_smul ((1/2:ℝ)^j)
  have hs : ContDiffAt ℝ 2 (v j + (1/2 : ℝ)^j • (fun z : X => ‖z‖^2)) (e x) := hv.add hq'
  unfold strict
  rw [hessian_coordinates hs,complexHessian_add hv hq',
    complexHessian_smul hq,complexHessian_norm_sq]
  rfl

theorem strict_positive (h : Approximation o u f B v U R) (j : ℕ)
    (x : E n) (hx : x ∈ ball ((e).symm o) R) :
    (KEBall.complexHessian (strict v j) x).PosDef := by
  rw [h.strict_hessian]
  exact Matrix.PosDef.posSemidef_add (h.positive j _ (mem_coordinates (ball_subset_closedBall hx)))
    (Matrix.PosDef.one.smul (by positivity))

theorem strict_limit (h : Approximation o u f B v U R) :
    BoundedLimit ((e).symm o) R
      (fun j => KEBall.complexHessian (strict v j)) (U ∘ e) := by
  have hε : BoundedLimit o R (fun j _ => (1/2 : ℝ)^j) (fun _ => 0) := by
    refine ⟨fun _ => continuousOn_const, ⟨Icc 0 1,isCompact_Icc,?_⟩,
      Eventually.of_forall fun _ => tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num) (by norm_num)⟩
    filter_upwards with j z _
    exact ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hc : Continuous (fun p : Herm n × ℝ => p.1 + p.2 • (1 : Herm n)) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  apply ((h.second.pair hε).map hc).coordinates.congr
  · exact fun j x _ => (h.strict_hessian j x).symm
  intro x _
  simp

end Approximation
end PDEWeak.Rough
