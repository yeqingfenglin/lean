import KahlerRigidity.VectorProduct
import KahlerRigidity.WeightedCaccioppoliError

/-!
# Multiplication of first-order scalar tests by smooth sections

The energy estimate is uniform over the scalar test space. Only the
section and its first derivative enter the constant.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open UniformSpace PoincareMT.LeviCivitaData.Dirichlet
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => EuclideanSpace ℝ (Fin m)
local notation "TX" => TangentSpace (𝓡 m)
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
local notation "IT" => ((𝓡 m).prod (𝓡 m))

variable {V W A : ∀ x : X, TangentSpace (𝓡 m) x} {θ : X → ℝ} {x : X}


variable {Ω : Set X} {C : ℝ}

omit [MeasurableSpace X] [BorelSpace X] in
theorem coefficient_bound (hθ : ContMDiff Iᵣ R ∞ θ)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (cV : HasCompactSupport V) :
    ∃ C : ℝ, 0 < C ∧ (∀ x, g.inner x (V x) (V x) * Real.exp (-θ x) ≤ C) ∧
      ∀ x, energy K V V x * Real.exp (-θ x) ≤ C := by
  have hi : ContMDiff Iᵣ R ∞ (fun x => g.inner x (V x) (V x)) :=
    fun x => (inner_reg g (Eventually.of_forall hV) (Eventually.of_forall hV)
      (x := x)).self_of_nhds
  obtain ⟨a,ha⟩ := cV.isCompact.exists_bound_of_continuousOn
    (hi.continuous.mul hθ.continuous.neg.rexp).continuousOn
  obtain ⟨b,hb⟩ := cV.isCompact.exists_bound_of_continuousOn
    ((energy_smooth K hV hV).continuous.mul hθ.continuous.neg.rexp).continuousOn
  let C := max 1 (max a b)
  have hc : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C,hc,fun x => ?_,fun x => ?_⟩
  · by_cases hx : x ∈ tsupport V
    · exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
        ((ha x hx).trans ((le_max_left _ _).trans (le_max_right _ _))))
    simpa [image_eq_zero_of_notMem_tsupport hx] using hc.le
  · by_cases hx : x ∈ tsupport V
    · exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
        ((hb x hx).trans ((le_max_right _ _).trans (le_max_right _ _))))
    simpa [energy,dbar_zero K hV hx] using hc.le

theorem test_product_bound (hθ : ContMDiff Iᵣ R ∞ θ)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (cV : HasCompactSupport V)
    (hC : 0 ≤ C)
    (hi : ∀ x, g.inner x (V x) (V x) * Real.exp (-θ x) ≤ C)
    (he : ∀ x, energy K V V x * Real.exp (-θ x) ≤ C) (a : EnergyTest D Ω) :
    dirPair K θ ((a:X → ℝ) • V) ((a:X → ℝ) • V) ≤ 4*C*‖a‖^2 := by
  let W := (a : X → ℝ) • V
  have hW : ContMDiff Iᵣ IT ∞ (T% W) := fun x => (a.smooth x).smul_section (hV x)
  have cW : HasCompactSupport W :=
    HasCompactSupport.of_support_subset_isCompact cV.isCompact fun x hx =>
      subset_tsupport V fun hz => hx (by change (a x) • V x = 0; rw [hz,smul_zero])
  rw [a.norm_sq,energyInner,← integral_add (a.integrable_mul a) (a.integrable_gradient a),
    ← integral_const_mul]
  refine integral_mono (integrable_energy K hθ hW hW cW)
    (((a.integrable_mul a).add (a.integrable_gradient a)).const_mul _) ?_
  intro x
  apply (mul_le_mul_of_nonneg_right (energy_product_le K a.smooth hV x)
    (Real.exp_pos (-θ x)).le).trans
  have h₁ := mul_le_mul_of_nonneg_left (he x) (sq_nonneg (a x))
  have h₂ := mul_le_mul_of_nonneg_left (hi x)
    (UniformWeight.inner_nonneg g x (D.gradient a x))
  linarith only [h₁,h₂,mul_nonneg hC (sq_nonneg (a x))]

theorem coefficient_mem (B : MeasurableFrame g)
    (hθ : ContMDiff Iᵣ R ∞ θ)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (cV : HasCompactSupport V)
    (hi : ∀ x, g.inner x (V x) (V x) * Real.exp (-θ x) ≤ C)
    {f : X → ℝ} (hf : MemLp f 2 g.volumeMeasure) :
    MemLp (B.weighted θ (f • V)) 2 g.volumeMeasure := by
  have h : B.weighted θ (f • V) = fun x => f x • B.weighted θ V x := by
    funext x
    rw [MeasurableFrame.weighted,MeasurableFrame.weighted,
      show (f • V) x = f x • V x by rfl,coords_smul,smul_comm]
  rw [h]
  refine hf.of_le_mul (c := Real.sqrt C)
    (hf.aestronglyMeasurable.smul (B.weighted_mem hθ.continuous hV cV).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  have hb : ‖B.weighted θ V x‖ ≤ Real.sqrt C :=
    Real.le_sqrt_of_sq_le ((B.norm_weighted θ V x).trans_le (hi x))
  rw [norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
