import PDEWeak.RoughHessianTrace
import PDEWeak.RoughHessianTests
import KEBall.DirichletBoundaryHessianCluster

/-!
# Almost everywhere convergence of the complex Hessians

Apply the translated test criterion to each of the two real combinations
of second derivatives which make up a complex Hessian entry. A finite
intersection gives a common set of full measure for the whole matrix.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Filter Metric Set MeasureTheory TopologicalSpace PshLines InteriorCMA
open scoped Topology ContDiff ComplexOrder Convolution ENNReal
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
noncomputable section
namespace PDEWeak.Rough
variable {n : ℕ} {o x : ComplexModel n} {u f : ComplexModel n → ℝ} {B : ℝ}
local notation "X" => ComplexModel n


theorem pos_trace (hs : BTSolution (interiorBall o) u f) (hu : Continuous u)
    (hB : 0 < B) (hΔ : LaplacianDensity o (3/2) u B) (j : ℕ)
    (hx : x ∈ ball o (23/16)) :
    (complexHessian (approx u j) x).PosSemidef ∧
      (complexHessian (approx u j) x).trace.re ≤ B :=
  ⟨(psh hs hu j).2.2 x hx,trace_bound hu hB hΔ j hx⟩

theorem real_entry (v : X → ℝ) (i k : Fin n) (y : X) :
    (complexHessian v y i k).re =
      component (coordinateVector i) (coordinateVector k) (Complex.I • coordinateVector i)
        (Complex.I • coordinateVector k) 1 v y := by
  simp [complexHessian,component,Complex.div_ofNat_re]

theorem imag_entry (v : X → ℝ) (i k : Fin n) (y : X) :
    (complexHessian v y i k).im =
      component (coordinateVector i) (Complex.I • coordinateVector k)
        (Complex.I • coordinateVector i) (coordinateVector k) (-1) v y := by
  simp [complexHessian,component,Complex.div_ofNat_im,sub_eq_add_neg]

theorem entry_limit (hs : BTSolution (interiorBall o) u f) (hu : Continuous u)
    (hB : 0 < B) (hΔ : LaplacianDensity o (3/2) u B) (i k : Fin n) :
    ∃ w : X → ℂ, ∀ᵐ y ∂volume.restrict (ball o (11/8)),
      Tendsto (fun j => complexHessian (approx u j) y i k) atTop (𝓝 (w y)) := by
  let a := coordinateVector i
  let b := coordinateVector k
  have hb (j : ℕ) (y : X) (hy : y ∈ ball o (23/16)) :
      ‖complexHessian (approx u j) y i k‖ ≤ B := by
    obtain ⟨hp,ht⟩ := pos_trace hs hu hB hΔ j hy
    exact (entry_le_trace hp i k).trans ht
  obtain ⟨g,hg⟩ := recover (o := o) (B := B)
    (continuous_component hu a b (Complex.I • a) (Complex.I • b) 1)
    (fun j y hy => by
      rw [← real_entry]
      exact (Complex.abs_re_le_norm _).trans (hb j y hy))
    (fun j z _ => test_component hu _ _ _ _ _ j z)
  obtain ⟨d,hd⟩ := recover (o := o) (B := B)
    (continuous_component hu a (Complex.I • b) (Complex.I • a) b (-1))
    (fun j y hy => by
      rw [← imag_entry]
      exact (Complex.abs_im_le_norm _).trans (hb j y hy))
    (fun j z _ => test_component hu _ _ _ _ _ j z)
  refine ⟨fun y => (g y : ℂ) + d y * Complex.I,?_⟩
  filter_upwards [hg,hd] with y h₁ h₂
  refine ((Filter.tendsto_ofReal_iff.mpr h₁).add
    ((Filter.tendsto_ofReal_iff.mpr h₂).mul_const Complex.I)).congr fun j => ?_
  simpa only [real_entry,imag_entry] using Complex.re_add_im (complexHessian (approx u j) y i k)

theorem matrix_limit_of_entries (hs : BTSolution (interiorBall o) u f) (hu : Continuous u)
    (hB : 0 < B) (hΔ : LaplacianDensity o (3/2) u B)
    (hentry : ∀ i k : Fin n, ∃ w : X → ℂ, ∀ᵐ y ∂volume.restrict (ball o (11/8)),
      Tendsto (fun j => complexHessian (approx u j) y i k) atTop (𝓝 (w y))) :
    ∃ U : X → Herm n, ∀ᵐ y ∂volume.restrict (ball o (11/8)),
      Tendsto (fun j => complexHessian (approx u j) y) atTop (𝓝 (U y)) ∧
        (U y).PosSemidef ∧ (U y).trace.re ≤ B := by
  choose w hw using hentry
  let U (y : X) : Herm n := fun i k => w i k y
  refine ⟨U,?_⟩
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hw i)),
    ae_restrict_mem measurableSet_ball] with y hy hy'
  have hh : Tendsto (fun j => complexHessian (approx u j) y) atTop (𝓝 (U y)) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (hy i))
  have hp (j : ℕ) := pos_trace hs hu hB hΔ j (ball_subset_ball (by norm_num) hy')
  have ht : Continuous (fun A : Herm n => A.trace.re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  exact ⟨hh,KEBall.dirichlet_posSemidef_of_tendsto_matrix hh
    (Eventually.of_forall (fun j => (hp j).1)),
    le_of_tendsto ((ht.tendsto _).comp hh) (Eventually.of_forall (fun j => (hp j).2))⟩

theorem matrix_limit (hs : BTSolution (interiorBall o) u f) (hu : Continuous u)
    (hB : 0 < B) (hΔ : LaplacianDensity o (3/2) u B) :
    ∃ U : X → Herm n, ∀ᵐ y ∂volume.restrict (ball o (11/8)),
      Tendsto (fun j => complexHessian (approx u j) y) atTop (𝓝 (U y)) ∧
        (U y).PosSemidef ∧ (U y).trace.re ≤ B := by
  exact matrix_limit_of_entries hs hu hB hΔ (entry_limit hs hu hB hΔ)

end PDEWeak.Rough
