import InteriorCMA.Translation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Green averages with values in a Banach space

Write the average as a single Bochner integral on a compact product.
This allows differentiation under the integral and scalar projection
by continuous linear functionals.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
open Metric Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace InteriorCMA.Regularity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u v : E → F} {t : ℝ}

def region (E : Type*) [NormedAddCommGroup E] (t : ℝ) : Set (ℝ × E) :=
  Icc 0 t ×ˢ closedBall 0 1

def factor (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (t : ℝ) :=
  (2 / t^2) * (volume.real (closedBall (0:E) 1))⁻¹

def G (u : E → F) (t : ℝ) (x : E) : F :=
  factor E t • ∫ z in region E t, z.1 • u (x+z.1 • z.2)

theorem compact_region (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (t : ℝ) : IsCompact (region E t) :=
  isCompact_Icc.prod (isCompact_closedBall _ _)

omit [CompleteSpace F] in
theorem int_shift (hu : Continuous u) (t : ℝ) (x : E) :
    IntegrableOn (fun z : ℝ × E => z.1 • u (x+z.1 • z.2)) (region E t) volume :=
  ContinuousOn.integrableOn_compact (compact_region E t) (by fun_prop)

omit [CompleteSpace F] in
theorem continuous_G (hu : Continuous u) (t : ℝ) : Continuous (G u t) := by
  let W (x : E) (z : ℝ × E) := z.1 • u (x+z.1 • z.2)
  have h : Continuous W.uncurry := by unfold W Function.uncurry; fun_prop
  exact continuous_const.smul (continuous_parametric_integral_of_continuous
    (μ := volume) h (compact_region E t))

theorem G_real {u : E → ℝ} (hu : Continuous u) (ht : 0 ≤ t) :
    G u t = green u t := by
  funext x
  unfold G region green factor ballMean
  have hi := int_shift hu t x
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod _ hi, intervalIntegral.integral_of_le ht,
    ← integral_Icc_eq_integral_Ioc]
  simp only [smul_eq_mul,integral_const_mul,setAverage_eq]
  simp_rw [mul_left_comm _ (volume.real (closedBall (0:E) 1))⁻¹,integral_const_mul]
  ring

theorem G_proj (hu : Continuous u) (ht : 0 ≤ t) (L : F →L[ℝ] ℝ) (x : E) :
    L (G u t x) = green (fun z => L (u z)) t x := by
  rw [← G_real (u := fun z => L (u z)) (L.continuous.comp hu) ht]
  unfold G
  rw [map_smul, ← L.integral_comp_comm (int_shift hu t x)]
  simp

omit [CompleteSpace F] in
theorem G_sub (hu : Continuous u) (hv : Continuous v) (t : ℝ) :
    G (u-v) t = G u t - G v t := by
  funext x
  simp only [G,Pi.sub_apply,smul_sub]
  rw [integral_sub (int_shift hu t x) (int_shift hv t x),smul_sub]

omit [CompleteSpace F] in
theorem G_deriv (hu : Differentiable ℝ u) (hc : Continuous (fderiv ℝ u)) (t : ℝ) (x : E) :
    HasFDerivAt (G u t) (G (fderiv ℝ u) t x) x := by
  let W (y : E) (z : ℝ × E) := z.1 • u (y+z.1 • z.2)
  let D (y : E) (z : ℝ × E) := z.1 • fderiv ℝ u (y+z.1 • z.2)
  have hw : Continuous W.uncurry := by
    have h := hu.continuous
    unfold W Function.uncurry
    fun_prop
  have hd : Continuous D.uncurry := by unfold D Function.uncurry; fun_prop
  obtain ⟨K,hK⟩ := ((isCompact_closedBall x 1).prod (compact_region E t)).exists_bound_of_continuousOn
    hd.continuousOn
  have hmeas := (compact_region E t).measurableSet
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict (region E t)) (F := W) (F' := D) (bound := fun _ => K)
    (closedBall_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun y => (int_shift hu.continuous t y).aestronglyMeasurable)
    (int_shift hu.continuous t x) (int_shift hc t x).aestronglyMeasurable
    (ae_restrict_of_forall_mem hmeas (fun z hz y hy => hK (y,z) ⟨hy,hz⟩))
    (integrableOn_const (compact_region E t).measure_lt_top.ne) (by
      filter_upwards with z
      intro y _
      simpa [Function.comp_def,W,D] using!
        (((hu (y+z.1 • z.2)).hasFDerivAt.comp y ((hasFDerivAt_id y).add_const (z.1 • z.2))).const_smul z.1))
  exact h.const_smul (factor E t)

end InteriorCMA.Regularity
