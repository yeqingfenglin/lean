import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Positivity

/-!
# The classical real Hessian operator

We use the sum of principal minors, an eigenvalue-free definition of the
elementary symmetric polynomial of the Hessian. The matrix is formed from
the second Fréchet derivative in the coordinate orthonormal basis.
-/

noncomputable section
namespace HessianEstimates.Classical
open MeasureTheory Set InnerProductSpace Laplacian
open scoped ENNReal Topology

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {Ω : Set (Space n)} {u : Space n → ℝ} {k : ℕ}

def hessian (u : Space n → ℝ) (x : Space n) : Matrix (Fin n) (Fin n) ℝ :=
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  Matrix.of fun i j => iteratedFDeriv ℝ 2 u x ![b i, b j]

def principalMinor (A : Matrix (Fin n) (Fin n) ℝ) (s : Finset (Fin n)) : ℝ :=
  (A.submatrix (fun i : s => i.val) (fun i : s => i.val)).det

def S (k : ℕ) (u : Space n → ℝ) (x : Space n) : ℝ :=
  ∑ s ∈ Finset.univ.powersetCard k, principalMinor (hessian u x) s

theorem S_one (u : Space n → ℝ) : S 1 u = Δ u := by
  funext x
  rw [S, Finset.powersetCard_one, Finset.sum_map,
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change principalMinor (hessian u x) {i} = _
  unfold principalMinor
  rw [Matrix.det_eq_elem_of_card_eq_one (by simp) (⟨i, by simp⟩ : ↥({i} : Finset (Fin n)))]
  rfl

theorem S_smul (c : ℝ) (k : ℕ) {x : Space n} (hu : ContDiffAt ℝ 2 u x) :
    S k (c • u) x = c ^ k * S k u x := by
  have hh : hessian (c • u) x = c • hessian u x := by
    ext i j
    simp only [hessian, Matrix.of_apply, Matrix.smul_apply]
    rw [iteratedFDeriv_const_smul_apply (i := 2) (by simpa using hu)]
    rfl
  rw [S, S, hh, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have he : principalMinor (c • hessian u x) s =
      (c • (hessian u x).submatrix (fun i : s => i.val) (fun i : s => i.val)).det := rfl
  rw [he, Matrix.det_smul, Fintype.card_coe, (Finset.mem_powersetCard.mp hs).2]
  rfl

theorem S_const (hk : 0 < k) (c : ℝ) (x : Space n) :
    S k (fun _ => c) x = 0 := by
  have hc : hessian (fun _ => c) x = hessian (0 : Space n → ℝ) x := by
    ext i j
    simp [hessian, Pi.zero_def, iteratedFDeriv_const_of_ne two_ne_zero]
  have hz := S_smul (u := (0 : Space n → ℝ)) (x := x) 0 k contDiffAt_const
  rw [zero_smul, zero_pow hk.ne', zero_mul] at hz
  unfold S at *
  rw [hc]
  exact hz

/-- Classical k-convexity on the domain. -/
def Admissible (Ω : Set (Space n)) (k : ℕ) (u : Space n → ℝ) : Prop :=
  ContDiffOn ℝ 2 u Ω ∧ ∀ j : ℕ, 0 < j → j ≤ k → ∀ x ∈ Ω, 0 ≤ S j u x

/-- Hessian measure restricted to Ω. On admissible functions the density
is nonnegative and taking its nonnegative real image changes no value. -/
def hessianMeasure (Ω : Set (Space n)) (k : ℕ) (u : Space n → ℝ) : Measure (Space n) :=
  (volume.restrict Ω).withDensity fun x => ENNReal.ofReal (S k u x)

theorem finite_hessianMeasure (hi : IntegrableOn (S k u) Ω) :
    IsFiniteMeasure (hessianMeasure Ω k u) :=
  isFiniteMeasure_withDensity hi.integrable.lintegral_lt_top.ne

theorem mass_eq (hΩ : IsOpen Ω) (hk : 0 < k) (hu : Admissible Ω k u)
    (hi : IntegrableOn (S k u) Ω) :
    (hessianMeasure Ω k u).real univ = ∫ x in Ω, S k u x := by
  have hnn : 0 ≤ᵐ[volume.restrict Ω] S k u :=
    (ae_restrict_mem hΩ.measurableSet).mono (fun x hx => hu.2 k hk le_rfl x hx)
  rw [measureReal_def, hessianMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, integral_eq_lintegral_of_nonneg_ae hnn hi.integrable.aestronglyMeasurable]

theorem hessianMeasure_smul (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (k : ℕ)
    {c : ℝ} (hc : 0 < c) :
    hessianMeasure Ω k (c • u) = ENNReal.ofReal (c ^ k) • hessianMeasure Ω k u := by
  unfold hessianMeasure
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  rw [S_smul c k ((hu x hx).contDiffAt (hΩ.mem_nhds hx)), ENNReal.ofReal_mul (pow_pos hc k).le]
  rfl

end HessianEstimates.Classical

