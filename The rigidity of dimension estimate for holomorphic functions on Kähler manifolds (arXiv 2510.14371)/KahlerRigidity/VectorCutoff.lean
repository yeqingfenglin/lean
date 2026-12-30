import KahlerRigidity.VectorProduct

/-!
# Integrated localization on smooth tangent fields

The same majorant of the cutoff error controls the two estimates needed
to test against the square of the cutoff.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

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


variable {χ : X → ℝ}

omit [MeasurableSpace X] [BorelSpace X] in
theorem section_localize (hχ : ContMDiff Iᵣ R ∞ χ)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (cV : HasCompactSupport V) :
    ContMDiff Iᵣ IT ∞ (T% (χ • V)) ∧ HasCompactSupport (χ • V) :=
  ⟨fun x => (hχ x).smul_section (hV x),
    HasCompactSupport.of_support_subset_isCompact cV.isCompact fun x hx =>
      subset_tsupport V fun hz => hx (by change χ x • V x = 0; rw [hz,smul_zero])⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem energy_twice_le (hχ : ContMDiff Iᵣ R ∞ χ) (hb : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (x : X) :
    energy K (χ • χ • V) (χ • χ • V) x ≤ 2 * energy K (χ • V) (χ • V) x +
      4 * g.inner x (D.gradient χ x) (D.gradient χ x) * g.inner x (V x) (V x) := by
  have hs : ContMDiff Iᵣ IT ∞ (T% (χ • V)) := fun y => (hχ y).smul_section (hV y)
  have ht : χ x ^ 2 ≤ 1 := pow_le_one₀ (hb x).1 (hb x).2
  refine (energy_product_le K hχ hs x).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (by linarith only [ht]) (energy_nonneg K _ _)
  · apply mul_le_mul_of_nonneg_left _
      (mul_nonneg (by norm_num) (UniformWeight.inner_nonneg g _ _))
    rw [show (χ • V) x = χ x • V x by rfl]
    simp only [map_smul,smul_apply,smul_eq_mul,← mul_assoc,← pow_two]
    exact mul_le_of_le_one_left (UniformWeight.inner_nonneg g _ _) ht

theorem dirPair_localize (hθ : ContMDiff Iᵣ R ∞ θ)
    (hχ : ContMDiff Iᵣ R ∞ χ) (hb : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (cV : HasCompactSupport V)
    {F : X → ℝ} (hi : Integrable F g.volumeMeasure)
    (hh : ∀ᵐ x ∂g.volumeMeasure,
      g.inner x (D.gradient χ x) (D.gradient χ x) *
        g.inner x (V x) (V x) * Real.exp (-θ x) ≤ F x) :
    dirPair K θ (χ • V) (χ • V) ≤ dirPair K θ V (χ • χ • V) + 2 * (∫ x, F x ∂g.volumeMeasure) ∧
    dirPair K θ (χ • χ • V) (χ • χ • V) ≤
      2 * dirPair K θ (χ • V) (χ • V) + 4 * (∫ x, F x ∂g.volumeMeasure) := by
  obtain ⟨hx,cx⟩ := section_localize hχ hV cV
  obtain ⟨hy,cy⟩ := section_localize hχ hx cx
  have h₁ := integrable_energy K hθ hx hx cx
  have h₂ := integrable_energy K hθ hy hy cy
  have h₃ := integrable_energy K hθ hV hy cy
  constructor
  · unfold dirPair
    rw [← integral_const_mul,← integral_add h₃ (hi.const_mul _)]
    refine integral_mono_ae h₁ (h₃.add (hi.const_mul _)) ?_
    filter_upwards [hh] with x h
    rw [energy_localize K hχ hV]
    linarith only [h]
  · unfold dirPair
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_add (h₁.const_mul _) (hi.const_mul _)]
    refine integral_mono_ae h₂ ((h₁.const_mul _).add (hi.const_mul _)) ?_
    filter_upwards [hh] with x h
    have h' := mul_le_mul_of_nonneg_right (energy_twice_le K hχ hb hV x)
      (Real.exp_pos (-θ x)).le
    linarith only [h,h']

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
