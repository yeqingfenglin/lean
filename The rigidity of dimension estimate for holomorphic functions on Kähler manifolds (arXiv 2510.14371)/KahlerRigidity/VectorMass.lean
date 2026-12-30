import KahlerRigidity.VectorMeasurable
import KahlerRigidity.WeightedSolution

/-!
# Square-integrable tangent fields with exponential weight

The frame appears only in the measurability condition. The local bounds
use the original tangent metric, including when tested against a smooth
section supported in a compact set.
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


open UniformWeight

namespace MeasurableFrame

section
omit [BorelSpace X]

variable (B : MeasurableFrame g)

def weighted (θ : X → ℝ) (V : TM) (x : X) : H :=
  halfWeight θ x • coords g B.field x (V x)

def unweight (θ : X → ℝ) (u : X → H) (x : X) : TX x :=
  (halfWeight θ x)⁻¹ • assemble B.field x (u x)

theorem weighted_unweight (θ : X → ℝ) (u : X → H) :
    B.weighted θ (B.unweight θ u) = u := by
  funext x
  rw [weighted,unweight,coords_smul,coords_assemble (B.ortho x)]
  exact smul_inv_smul₀ (halfWeight_pos θ x).ne' _

theorem norm_weighted (θ : X → ℝ) (V : TM) (x : X) :
    ‖B.weighted θ V x‖^2 = g.inner x (V x) (V x) * Real.exp (-θ x) := by
  rw [weighted,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,halfWeight_sq,
    coords_norm (B.ortho x),mul_comm]

theorem inner_weighted (θ : X → ℝ) (V W : TM) (x : X) :
    ⟪B.weighted θ V x,B.weighted θ W x⟫_ℝ =
      g.inner x (V x) (W x) * Real.exp (-θ x) := by
  rw [weighted,weighted,real_inner_smul_left,real_inner_smul_right,← mul_assoc,
    ← pow_two,halfWeight_sq,coords_inner (B.ortho x),mul_comm]

theorem weighted_add (θ : X → ℝ) (V W : TM) :
    B.weighted θ (V+W) = B.weighted θ V + B.weighted θ W := by
  funext x
  simp only [weighted,Pi.add_apply,coords_add,smul_add]

theorem weighted_sub (θ : X → ℝ) (V W : TM) :
    B.weighted θ (V-W) = B.weighted θ V - B.weighted θ W := by
  funext x
  simp only [weighted,Pi.sub_apply,coords_sub,smul_sub]

theorem weighted_smul (θ : X → ℝ) (V : TM) (r : ℝ) :
    B.weighted θ (r • V) = r • B.weighted θ V := by
  funext x
  simp only [weighted,Pi.smul_apply,coords_smul]
  exact smul_comm ..

end

variable (B : MeasurableFrame g)

theorem weighted_mem (hθ : Continuous θ)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (cV : HasCompactSupport V) :
    MemLp (B.weighted θ V) 2 g.volumeMeasure := by
  let _ := g.volumeMeasure_isLocallyFinite
  have hm : AEStronglyMeasurable (B.weighted θ V) g.volumeMeasure :=
    ((halfWeight_continuous hθ).measurable.smul (B.meas V hV)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  simp_rw [B.norm_weighted]
  have hi : ContMDiff Iᵣ R ∞ (fun x => g.inner x (V x) (V x)) :=
    fun x => (inner_reg g (Eventually.of_forall hV) (Eventually.of_forall hV)
      (x := x)).self_of_nhds
  apply (hi.continuous.mul hθ.neg.rexp).integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact cV.isCompact fun x hx =>
    subset_tsupport V fun hz => hx ?_
  simp [hz]

theorem local_mem (hθ : Continuous θ)
    (hu : MemLp (B.weighted θ V) 2 g.volumeMeasure) {S : Set X} (hS : IsCompact S) :
    MemLp (fun x => coords g B.field x (V x)) 2 (g.volumeMeasure.restrict S) := by
  have hc := (halfWeight_continuous hθ).inv₀ (fun x => (halfWeight_pos θ x).ne')
  have he : (fun x => coords g B.field x (V x)) =
      (fun x => (halfWeight θ x)⁻¹ • B.weighted θ V x) := by
    funext x
    exact (inv_smul_smul₀ (halfWeight_pos θ x).ne' _).symm
  rw [he]
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn hc.continuousOn
  refine (hu.restrict (s := S)).of_le_mul (c := C)
    (hc.aestronglyMeasurable.smul hu.aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
  exact (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))

end MeasurableFrame

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
