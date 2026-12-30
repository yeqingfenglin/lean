import KahlerRigidity.VectorEnergyError
import PoincareLib.Geometry.Manifold.PartitionOfUnity.CompactSupport

/-!
# Scalar Sobolev representatives for vector-valued weak solutions

Keep the exponential density on the scalar component. It will be
removed from the reconstruction by rescaling the smooth frame.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open PoincareMT.LeviCivitaData.Dirichlet
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => EuclideanSpace ℝ (Fin m)
local notation "TX" => TangentSpace (𝓡 m)
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
local notation "IT" => ((𝓡 m).prod 𝓘(ℝ, H))

variable {V W A : (y : X) → TangentSpace (𝓡 m) y} {θ : X → ℝ} {x : X}

variable {f : X → ℝ}


variable [MeasurableSpace X] [BorelSpace X] {Ω : Set X}
  (B : MeasurableFrame g) {Z : (x : X) → TangentSpace (𝓡 m) x}

section

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {a b : Y → EuclideanSpace ℝ (Fin m)}

theorem pair_integrable (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    Integrable (fun x => ⟪a x,b x⟫_ℝ) μ := by
  have hi := L2.integrable_inner (𝕜 := ℝ) (ha.toLp a) (hb.toLp b)
  apply hi.congr
  filter_upwards [ha.coeFn_toLp,hb.coeFn_toLp] with x hx hy using congrArg₂ _ hx hy

theorem pair_sq (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    (∫ x, ⟪a x,b x⟫_ℝ ∂μ)^2 ≤ ‖ha.toLp a‖^2 * ∫ x, ‖b x‖^2 ∂μ := by
  have he : (∫ x, ⟪a x,b x⟫_ℝ ∂μ) = ⟪ha.toLp a,hb.toLp b⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp,hb.coeFn_toLp] with x hx hy using (congrArg₂ _ hx hy).symm
  have hn : (∫ x, ‖b x‖^2 ∂μ) = ‖hb.toLp b‖^2 := by
    rw [← real_inner_self_eq_norm_sq (hb.toLp b),L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hb.coeFn_toLp] with x hx
    rw [hx,real_inner_self_eq_norm_sq]
  rw [he,hn,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _

end

theorem weighted_component_mem (hθ : Continuous θ)
    (hu : MemLp (B.weighted θ V) 2 g.volumeMeasure)
    (hZ : ContMDiff Iᵣ IT ∞ (T% Z)) (cZ : HasCompactSupport Z) :
    MemLp (fun x => g.inner x (V x) (Z x) * Real.exp (-θ x)) 2 g.volumeMeasure := by
  simp_rw [← B.inner_weighted θ V Z]
  obtain ⟨C,hC,h⟩ := weighted_norm_bound B hθ hZ cZ
  refine hu.of_le_mul (c := Real.sqrt C)
    (hu.aestronglyMeasurable.inner (B.weighted_mem hθ hZ cZ).aestronglyMeasurable) ?_
  filter_upwards with x
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (h x)) (norm_nonneg _)

theorem weighted_test_bound (hθ : ContMDiff Iᵣ R ∞ θ)
    (hu : MemLp (B.weighted θ V) 2 g.volumeMeasure)
    (he : ∀ W : TM, ContMDiff Iᵣ IT ∞ (T% W) → HasCompactSupport W →
      (∫ x, g.inner x (V x) (weightedLaplacian K θ W x) * Real.exp (-θ x) ∂g.volumeMeasure) = 0)
    (hZ : ContMDiff Iᵣ IT ∞ (T% Z)) (cZ : HasCompactSupport Z) (Ω : Set X) :
    ∃ M ≥ 0, ∀ w : EnergyTest D Ω,
      (∫ x, (g.inner x (V x) (Z x) * Real.exp (-θ x)) *
        (w x - D.laplacian w x) ∂g.volumeMeasure)^2 ≤ M * ‖w‖^2 := by
  obtain ⟨C,hC,h⟩ := testRemainder_sq K B hθ hZ cZ Ω
  refine ⟨‖hu.toLp (B.weighted θ V)‖^2 * C, by positivity, fun w => ?_⟩
  let W := (w : X → ℝ) • Z
  have hW : ContMDiff Iᵣ IT ∞ (T% W) := fun x => (w.smooth x).smul_section (hZ x)
  have cW : HasCompactSupport W := cZ.smul_left
  let Y := weightedLaplacian K θ W
  let A := testRemainder K θ w Z
  have hY := B.weighted_mem hθ.continuous (weightedLaplacian_smooth K hθ hW)
    (weightedLaplacian_support K θ hW cW)
  have hA := testRemainder_mem K B hθ hZ cZ w.smooth
  have hz : (∫ x, ⟪B.weighted θ V x,B.weighted θ Y x⟫_ℝ ∂g.volumeMeasure) = 0 := by
    simp_rw [B.inner_weighted θ V Y]
    exact he W hW cW
  have heq : (∫ x, (g.inner x (V x) (Z x) * Real.exp (-θ x)) *
        (w x - D.laplacian w x) ∂g.volumeMeasure) =
      ∫ x, ⟪B.weighted θ V x,B.weighted θ A x⟫_ℝ ∂g.volumeMeasure := by
    conv_rhs =>
      rw [← add_zero (∫ x, ⟪B.weighted θ V x,B.weighted θ A x⟫_ℝ ∂g.volumeMeasure),
        ← hz,← integral_add (pair_integrable hu hA) (pair_integrable hu hY)]
    apply integral_congr_ae
    filter_upwards with x
    rw [← inner_add_right, ← Pi.add_apply, ← B.weighted_add]
    have hadd : A + Y = ((w : X → ℝ) - D.laplacian w) • Z := sub_add_cancel _ _
    rw [hadd,B.inner_weighted,Pi.smul_apply',Pi.sub_apply,map_smul,smul_eq_mul]
    ring
  rw [heq,mul_assoc]
  exact (pair_sq hu hA).trans (mul_le_mul_of_nonneg_left (h w) (sq_nonneg _))

theorem weighted_component_energy [ConnectedSpace X]
    (hm : 0 < m) (hθ : ContMDiff Iᵣ R ∞ θ)
    (hu : MemLp (B.weighted θ V) 2 g.volumeMeasure)
    (he : ∀ W : TM, ContMDiff Iᵣ IT ∞ (T% W) → HasCompactSupport W →
      (∫ x, g.inner x (V x) (weightedLaplacian K θ W x) * Real.exp (-θ x) ∂g.volumeMeasure) = 0)
    (hZ : ContMDiff Iᵣ IT ∞ (T% Z)) (cZ : HasCompactSupport Z)
    (hΩ : IsOpen Ω) (hC : IsCompact (closure Ω)) (hs : tsupport Z ⊆ Ω) :
    ∃ a : H1Zero D Ω, (toL2 D Ω a : X → ℝ) =ᵐ[g.volumeMeasure]
      fun x => g.inner x (V x) (Z x) * Real.exp (-θ x) := by
  obtain ⟨M,hM,h⟩ := weighted_test_bound K B hθ hu he hZ cZ Ω
  obtain ⟨χ,hχ,cχ,sχ,_,hone⟩ := exists_contMDiff_cutoff_of_isCompact (n:=m) cZ.isCompact hΩ hs
  let η : EnergyTest D Ω := ⟨χ,hχ,cχ,sχ⟩
  refine UniformWeight.in_energy_of_test_bound hm hΩ hC
    (weighted_component_mem B hθ.continuous hu hZ cZ) η ?_ hM h
  intro x hx
  apply hone x
  exact subset_tsupport Z (fun hz => hx (by simp [hz]))

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
