import PDEWeak.RoughFullNorm
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Theorem 1.2 from the canonical Bedford–Taylor measure

Writing the equation as an equality on Borel sets keeps the sign of the
given L¹ function. In particular positivity of the measure forces the
density to be nonnegative almost everywhere. The factor n! / πⁿ converts
the coordinate determinant to the normalization of the top measure.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal
open PshLines KEBall.BedfordTaylor
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocallyBoundedPshOn)
open InteriorCMA InteriorCMA.Density
noncomputable section
namespace PDEWeak
variable {n : ℕ} {α m L U : ℝ}
local notation "X" => ComplexModel n

/-- The equality of measures in real integral form. Coercion to the
extended reals on both sides retains the sign of the integral and an
infinite measure value, if any. -/
def HasDeterminantDensity {Ω : Opens X} {u : X → ℝ}
    (hp : IsLocallyBoundedPshOn Ω u) (f : X → ℝ) : Prop :=
  ∀ s : Set X, MeasurableSet s →
    (topMeasure hp s : EReal) = (((n.factorial : ℝ) / Real.pi ^ n) *
      (∫ z in s, f z ∂volume.restrict (Ω : Set X)) : ℝ)

/-- The local BT formulation with a nonnegative density is equivalent
to the signed integral formula for an integrable density. -/
theorem btSolution_iff_determinant_density {Ω : Opens X} {u f : X → ℝ}
    (hp : IsLocallyBoundedPshOn Ω u) (hf : IntegrableOn f Ω volume) :
    BTSolution Ω u f ↔ HasDeterminantDensity hp f := by
  let μ := volume.restrict (Ω : Set X)
  let c := (n.factorial : ℝ) / Real.pi ^ n
  have hc : 0 < c := by unfold c; positivity
  have hdet (hf0 : 0 ≤ᵐ[μ] f) (s : Set X) (hs : MeasurableSet s) :
      (determinantMeasure Ω f s : EReal) = (c * ∫ z in s, f z ∂μ : ℝ) := by
    have hn : 0 ≤ᵐ[μ.restrict s] fun z => c * f z :=
      (ae_restrict_of_ae hf0).mono fun _ h => mul_nonneg hc.le h
    have hi : Integrable (fun z => c * f z) (μ.restrict s) :=
      ((show Integrable f μ from hf).restrict).const_mul c
    change ((μ.withDensity (fun z => ENNReal.ofReal (c * f z))) s : EReal) = _
    rw [withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal hi hn,
      EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg_of_ae hn), integral_const_mul]
  constructor
  · intro h s hs
    rw [(local_measure_iff_top_measure hp).mp h.equation]
    exact hdet h.nonnegative s hs
  intro h
  have hn : 0 ≤ᵐ[μ] f := by
    refine ae_nonneg_of_forall_setIntegral_nonneg (show Integrable f μ from hf) ?_
    intro s hs _
    have hpos : 0 ≤ c * ∫ z in s, f z ∂μ := EReal.coe_nonneg.mp
      ((EReal.coe_ennreal_nonneg _).trans_eq (h s hs))
    exact nonneg_of_mul_nonneg_right hpos hc
  refine ⟨hn,hf.aemeasurable,(local_measure_iff_top_measure hp).mpr ?_⟩
  ext s hs
  exact EReal.coe_ennreal_injective ((h s hs).trans (hdet hn s hs).symm)

/-- The rough-density interior C¹,¹ estimate, Theorem 1.2.
The bound uses only dimension, exponent, initial norm, density floor,
lower Laplacian bound and an upper bound for the mean of the root. -/
theorem interior_c11_theorem_1_2 (hn : 2 ≤ n)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1) (hU : 0 ≤ U)
    (hm : 0 < m) (hL : 0 ≤ L) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (o : X) (u f : X → ℝ)
      (hu : ContDiffOn ℝ 1 u (ball o 2))
      (hp : PlurisubharmonicOn (fun z => (u z : EReal)) (ball o 2)),
      c1HolderNorm u (ball o 2) α ≤ ENNReal.ofReal U →
      HasDeterminantDensity
        (locally_bounded_psh (Ω := interiorBall o) hu.continuousOn hp) f →
      IntegrableOn f (ball o 2) volume →
      (∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z) → Lower o (root f) L →
      (⨍ z in ball o 2, root f z) ≤ M →
      ContDiffOn ℝ 1 u (ball o 1) ∧ c1HolderNorm u (ball o 1) 1 ≤ ENNReal.ofReal C := by
  obtain ⟨C,hC,h⟩ := interior_c11_full_norm hn hα hα1 hU hm hL M
  refine ⟨C,hC,?_⟩
  intro o u f hu hp hsize he hf
  have hs := (btSolution_iff_determinant_density _ hf).mpr he
  exact h o u f hs hu hsize hf

end PDEWeak
