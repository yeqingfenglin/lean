import PDEWeak.RoughNewtonBounded
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Matrix representatives of the distributional Newton Hessian

Fix a real orthonormal basis and choose a bounded representative for each
second derivative. Symmetry of the Hessian on smooth tests and uniqueness
of locally integrable distributions give simultaneous symmetry almost
everywhere. The matrix norm is the maximum of the absolute entries.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology ENNReal Matrix.Norms.Elementwise
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak.RoughNewton

variable {n : ℕ} {o a b : ComplexModel n} {F G K : ComplexModel n → ℝ} {A : ℝ}
local notation "X" => ComplexModel n
local notation "I" => Fin (2*n)

/-- The standard real orthonormal basis, indexed by the real dimension. -/
def realBasis (n : ℕ) : OrthonormalBasis (Fin (2*n)) ℝ (ComplexModel n) :=
  (stdOrthonormalBasis ℝ (ComplexModel n)).reindex (finCongr (dim n))

private theorem product_integrable (hG : IntegrableOn G (ball o 1) volume)
    {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (ht : tsupport φ ⊆ ball o 1) :
    Integrable (fun x => G x * φ x) volume := by
  apply (hG.mul_continuousOn_of_subset hφ.continuous.continuousOn measurableSet_ball
    (isCompact_closedBall _ _) ball_subset_closedBall).integrable_of_forall_notMem_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (mt (@ht x) hx), mul_zero]

/-- Representatives of the two mixed derivatives coincide on the unit ball. -/
theorem mixed_ae_eq (hG : RoughPoisson.Entry o 1 F a b G)
    (hK : RoughPoisson.Entry o 1 F b a K)
    (hg : MemLp G ⊤ (volume.restrict (ball o 1)))
    (hk : MemLp K ⊤ (volume.restrict (ball o 1))) :
    G =ᵐ[volume.restrict (ball o 1)] K := by
  let _ : IsFiniteMeasure (volume.restrict (ball o 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi : IntegrableOn G (ball o 1) volume := hg.integrable le_top
  have hj : IntegrableOn K (ball o 1) volume := hk.integrable le_top
  have h : ∀ᵐ x ∂volume, x ∈ ball o 1 → (G - K) x = 0 := by
    apply isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hi.sub hj).locallyIntegrableOn
    intro φ hφ _ ht
    have he (x : X) :
        fderiv ℝ (fderiv ℝ φ) x a b = fderiv ℝ (fderiv ℝ φ) x b a :=
      (contDiff_infty.mp hφ 2).contDiffAt.isSymmSndFDerivAt (by simp) a b
    simp only [smul_eq_mul, Pi.sub_apply, mul_comm (φ _), sub_mul]
    rw [integral_sub (product_integrable hi hφ ht) (product_integrable hj hφ ht),
      hG φ hφ ht, hK φ hφ ht]
    simp only [he, sub_self]
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_ball] with x hx hx'
  exact sub_eq_zero.mp (hx hx')

/-- A simultaneous measurable symmetric Hessian matrix in any prescribed
real orthonormal basis, with no loss in the entrywise bound. -/
theorem BoundedHessian.matrix (h : BoundedHessian o F A) (hA : 0 ≤ A)
    (b : OrthonormalBasis I ℝ X) :
    ∃ H : X → Matrix I I ℝ,
      (∀ i j, RoughPoisson.Entry o 1 F (b i) (b j) (fun x => H x i j)) ∧
      MemLp H ⊤ (volume.restrict (ball o 1)) ∧
      ∀ᵐ x ∂volume.restrict (ball o 1), (H x).IsSymm ∧ ‖H x‖ ≤ A := by
  choose g hg hi hb using fun i j => h (b i) (b j) (b.norm_eq_one i) (b.norm_eq_one j)
  let H (x : X) : Matrix I I ℝ := fun i j => g i j x
  have hm : AEStronglyMeasurable H (volume.restrict (ball o 1)) := by
    have hπ : AEMeasurable (fun x i j => g i j x) (volume.restrict (ball o 1)) :=
      aemeasurable_pi_lambda _ fun i => aemeasurable_pi_lambda _ fun j =>
        (hi i j).aestronglyMeasurable.aemeasurable
    exact hπ.aestronglyMeasurable
  have hn : ∀ᵐ x ∂volume.restrict (ball o 1), ‖H x‖ ≤ A := by
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hb i))] with x hx
    exact (Matrix.norm_le_iff hA).mpr fun i j =>
      (Real.norm_eq_abs _).trans_le (hx i j)
  have hs (i j : I) : g j i =ᵐ[volume.restrict (ball o 1)] g i j :=
    mixed_ae_eq (hg j i) (hg i j) (hi j i) (hi i j)
  refine ⟨H, hg, memLp_top_of_bound hm A hn, ?_⟩
  filter_upwards [hn, ae_all_iff.mpr (fun i => ae_all_iff.mpr (hs i))] with x hx hx'
  exact ⟨Matrix.IsSymm.ext hx', hx⟩

/-- The same conclusion with the basis supplied by the construction. -/
theorem BoundedHessian.exists_matrix (h : BoundedHessian o F A) (hA : 0 ≤ A) :
    ∃ (b : OrthonormalBasis I ℝ X) (H : X → Matrix I I ℝ),
      (∀ i j, RoughPoisson.Entry o 1 F (b i) (b j) (fun x => H x i j)) ∧
      MemLp H ⊤ (volume.restrict (ball o 1)) ∧
      ∀ᵐ x ∂volume.restrict (ball o 1), (H x).IsSymm ∧ ‖H x‖ ≤ A :=
  ⟨realBasis n, h.matrix hA (realBasis n)⟩

end PDEWeak.RoughNewton
