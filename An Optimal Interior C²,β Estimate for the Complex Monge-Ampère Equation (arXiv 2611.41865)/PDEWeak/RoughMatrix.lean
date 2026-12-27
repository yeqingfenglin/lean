import PDEWeak.RoughMollifierStrong
import PDEWeak.RoughHessianDeterminant
import PDEWeak.RoughEllipticity

/-!
# The weak complex Hessian throughout the ball of radius 3/2

Each real component of a complex entry is a linear combination of two
weak directional derivatives. Their common mollification sequence determines
the matrix almost everywhere. Positivity and the trace bound pass to this
limit, and Bedford–Taylor continuity identifies its determinant.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Filter Metric Set MeasureTheory TopologicalSpace PshLines InteriorCMA
open scoped Topology ContDiff ComplexOrder ENNReal Matrix.Norms.Elementwise
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
noncomputable section
namespace PDEWeak
open RoughPoisson
variable {n : ℕ} {o : ComplexModel n} {u f : ComplexModel n → ℝ} {r R B : ℝ}
local notation "X" => ComplexModel n

namespace Rough

/-- Distributional equality with the complex Hessian, tested on both
real components of every matrix entry. -/
def WeakComplexHessian (o : X) (r : ℝ) (u : X → ℝ) (U : X → Herm n) : Prop :=
  ∀ i k : Fin n, ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball o r →
    (∫ y, (U y i k).re * ψ y) = (∫ y, u y * (complexHessian ψ y i k).re) ∧
    (∫ y, (U y i k).im * ψ y) = (∫ y, u y * (complexHessian ψ y i k).im)

private theorem product_integrable {F ψ : X → ℝ}
    (hF : MemLp F 2 (volume.restrict (ball o R)))
    (hψ : ContDiff ℝ ∞ ψ) (ht : tsupport ψ ⊆ ball o R) :
    Integrable (fun y => F y * ψ y) volume := by
  let _ : IsFiniteMeasure (volume.restrict (ball o R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hf : IntegrableOn F (ball o R) volume := hF.integrable (by norm_num)
  apply (hf.mul_continuousOn_of_subset hψ.continuous.continuousOn measurableSet_ball
    (isCompact_closedBall _ _) ball_subset_closedBall).integrable_of_forall_notMem_eq_zero
  intro y hy
  rw [image_eq_zero_of_notMem_tsupport (mt (@ht y) hy), mul_zero]

theorem component_pair {F G ψ : X → ℝ} {a b c d : X}
    (h : MemLp u 2 (volume.restrict (ball o R))) (hF : Entry o R u a b F) (hG : Entry o R u c d G)
    (hf : MemLp F 2 (volume.restrict (ball o R)))
    (hg : MemLp G 2 (volume.restrict (ball o R)))
    (hψ : ContDiff ℝ ∞ ψ) (ht : tsupport ψ ⊆ ball o R) (s : ℝ) :
    (∫ y, ((F y + s * G y) / 4) * ψ y) =
      ∫ y, u y * component a b c d s ψ y := by
  have hi (v w : X) := product_integrable h (smooth_second hψ v w)
    ((support_second ψ v w).trans ht)
  simp only [component, realHessian_eq_fderiv, div_mul_eq_mul_div, ← mul_div_assoc,
    add_mul, mul_add, mul_assoc s, mul_left_comm _ s]
  rw [integral_div, integral_div,
    integral_add (product_integrable hf hψ ht) ((product_integrable hg hψ ht).const_mul s),
    integral_add (hi a b) ((hi c d).const_mul s), integral_const_mul, integral_const_mul,
    hF ψ hψ ht, hG ψ hψ ht]

private theorem complex_entry (h : W2p o R u 2) (hu : Continuous u)
    (hi : r + 1/32 ≤ R) (i k : Fin n) :
    ∃ w : X → ℂ,
      (∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball o r →
        (∫ y, (w y).re * ψ y) = (∫ y, u y * (complexHessian ψ y i k).re) ∧
        (∫ y, (w y).im * ψ y) = (∫ y, u y * (complexHessian ψ y i k).im)) ∧
      ∀ᵐ y ∂volume.restrict (ball o r),
        Tendsto (fun j => complexHessian (approx u j) y i k) atTop (𝓝 (w y)) := by
  let a := coordinateVector i
  let b := coordinateVector k
  have hlim := h.real_approximation hu hi
  obtain ⟨A,hA,hA',lA,_⟩ := hlim a b
  obtain ⟨D,hD,hD',lD,_⟩ := hlim (Complex.I • a) (Complex.I • b)
  obtain ⟨F,hF,hF',lF,_⟩ := hlim a (Complex.I • b)
  obtain ⟨G,hG,hG',lG,_⟩ := hlim (Complex.I • a) b
  refine ⟨fun y => ⟨(A y + 1 * D y)/4, (F y + -1 * G y)/4⟩, ?_, ?_⟩
  · intro ψ hψ ht
    have hu' := h.zero.mono_measure (Measure.restrict_mono
      (ball_subset_ball (show r ≤ R by linarith)) le_rfl)
    simp only [real_entry, imag_entry]
    exact ⟨component_pair hu' hA hD hA' hD' hψ ht 1,
      component_pair hu' hF hG hF' hG' hψ ht (-1)⟩
  filter_upwards [lA,lD,lF,lG] with y ha hd hf hg
  have hre := (ha.add (hd.const_mul 1)).div_const 4
  have him := (hf.add (hg.const_mul (-1))).div_const 4
  rw [← Complex.re_add_im (⟨(A y + 1 * D y)/4, (F y + -1 * G y)/4⟩ : ℂ)]
  refine ((Filter.tendsto_ofReal_iff.mpr hre).add
    ((Filter.tendsto_ofReal_iff.mpr him).mul_const Complex.I)).congr fun j => ?_
  simpa only [real_entry, imag_entry, component] using
    Complex.re_add_im (complexHessian (approx u j) y i k)

/-- Combining the limits of the real entries gives a single weak matrix. -/
theorem complex_approximation (h : W2p o R u 2) (hu : Continuous u)
    (hi : r + 1/32 ≤ R) :
    ∃ U : X → Herm n, WeakComplexHessian o r u U ∧
      ∀ᵐ y ∂volume.restrict (ball o r),
        Tendsto (fun j => complexHessian (approx u j) y) atTop (𝓝 (U y)) := by
  choose w hw hlim using complex_entry h hu hi
  refine ⟨fun y i k => w i k y,hw,?_⟩
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hlim i))] with y hy
  exact tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (hy i))

end Rough
open Rough

/-- The larger ball contains the supports of the translated mollifiers and
an intermediate Sobolev ball. No regularity of the determinant is required. -/
theorem BTSolution.rough_matrix_radius [NeZero n] (hs : BTSolution (interiorBall o) u f)
    (hu : Continuous u) (hc : ContDiffOn ℝ 1 u (ball o 2))
    (hB : 0 < B) (hΔ : LaplacianDensity o R u B)
    (hr : 0 < r) (hi : r + 1/32 < R) (hR : R ≤ 2) :
    ∃ U : X → Herm n, WeakComplexHessian o r u U ∧
      MemLp U ⊤ (volume.restrict (ball o r)) ∧
      ∀ᵐ y ∂volume.restrict (ball o r), (U y).PosSemidef ∧
        (U y).trace.re ≤ B ∧ (U y).det.re = f y ∧
        Tendsto (fun j => complexHessian (approx u j) y) atTop (𝓝 (U y)) := by
  have hW : W2p o (r + 1/32) u 2 := interior_W2p hu
    (hc.mono (ball_subset_ball hR)) hB.le hΔ (by positivity) hi _ (by norm_num) (by norm_num)
  obtain ⟨U,hw,hlim⟩ := complex_approximation hW hu (r := r) le_rfl
  let Ω : Opens X := ⟨ball o r,isOpen_ball⟩
  have hΩ : Ω ≤ interiorBall o := ball_subset_ball (show r ≤ 2 by linarith)
  have hp (j : ℕ) (y : X) (hy : y ∈ ball o r) :
      (complexHessian (approx u j) y).PosSemidef ∧
        (complexHessian (approx u j) y).trace.re ≤ B :=
    ⟨(psh_radius hs hu (hi.le.trans hR) j).2.2 y hy,
      trace_bound_radius hu hB hΔ hi.le j hy⟩
  have hl : ∀ᵐ y ∂volume.restrict (ball o r),
      Tendsto (fun j => complexHessian (approx u j) y) atTop (𝓝 (U y)) ∧
        (U y).PosSemidef ∧ (U y).trace.re ≤ B := by
    filter_upwards [hlim,ae_restrict_mem measurableSet_ball] with y hh hy'
    have ht : Continuous (fun A : Herm n => A.trace.re) :=
      Complex.continuous_re.comp continuous_id.matrix_trace
    exact ⟨hh, KEBall.dirichlet_posSemidef_of_tendsto_matrix hh
      (Eventually.of_forall (fun j => (hp j y hy').1)),
      le_of_tendsto ((ht.tendsto _).comp hh) (Eventually.of_forall (fun j => (hp j y hy').2))⟩
  have hd := identify (hs.restrict hΩ) (smooth hu) hp (uniform_approx o r hu) hl
  refine ⟨U,hw,memLp_top_of_bound ?_ B ?_,?_⟩
  · have hm (j : ℕ) : Continuous (complexHessian (approx u j)) :=
      continuous_iff_continuousAt.mpr (fun _ => hessian_continuous_at (two hu j).contDiffAt)
    exact aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hm j).aestronglyMeasurable)
      (hl.mono fun _ hy => hy.1)
  · filter_upwards [hl] with y hy using norm_of_trace hy.2.1 hy.2.2
  filter_upwards [hl,hd] with y hy he using ⟨hy.2.1,hy.2.2,he,hy.1⟩

/-- The bounded weak complex Hessian and determinant identity on the
full ball of radius 3/2 in Section 4. -/
theorem BTSolution.rough_matrix [NeZero n] (hs : BTSolution (interiorBall o) u f)
    (hu : Continuous u) (hc : ContDiffOn ℝ 1 u (ball o 2))
    (hB : 0 < B) (hΔ : LaplacianDensity o (7/4) u B) :
    ∃ U : X → Herm n, WeakComplexHessian o (3/2) u U ∧
      MemLp U ⊤ (volume.restrict (ball o (3/2))) ∧
      ∀ᵐ y ∂volume.restrict (ball o (3/2)), (U y).PosSemidef ∧
        (U y).trace.re ≤ B ∧ (U y).det.re = f y ∧
        Tendsto (fun j => complexHessian (approx u j) y) atTop (𝓝 (U y)) :=
  hs.rough_matrix_radius hu hc hB hΔ (by norm_num) (by norm_num) (by norm_num)

end PDEWeak
