import KahlerRigidity.VectorTest

/-!
# Extending the tested energy inequality to the Sobolev completion

The test Laplacian stays smooth. Passing to the limit on the other
factor requires only the L² inclusion of the scalar Sobolev space.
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

theorem scalar_pair_continuous (g : RiemannianMetric m X) (D : LeviCivitaData g)
    (hθ : ContMDiff Iᵣ R ∞ θ) (hV : ContMDiff Iᵣ IT ∞ (T% V))
    (hW : ContMDiff Iᵣ IT ∞ (T% W)) (cW : HasCompactSupport W) :
    Continuous (fun u : H1Zero D Ω =>
      massPair g θ ((fun x => toL2 D Ω u x) • V) W) := by
  let f := fun x => g.inner x (V x) (W x) * Real.exp (-θ x)
  have hi : ContMDiff Iᵣ R ∞ (fun x => g.inner x (V x) (W x)) :=
    fun x => (inner_reg g (Eventually.of_forall hV) (Eventually.of_forall hW)
      (x := x)).self_of_nhds
  have hf : MemLp f 2 g.volumeMeasure := by
    apply (hi.continuous.mul hθ.continuous.neg.rexp).memLp_of_hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact cW.isCompact fun x hx =>
      subset_tsupport W fun hz => hx ?_
    simp [hz]
  let L := (innerSL ℝ (hf.toLp f)).comp (toL2 D Ω)
  convert L.continuous using 1
  funext u
  change _ = ⟪hf.toLp f,toL2 D Ω u⟫_ℝ
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  change g.inner x (toL2 D Ω u x • V x) (W x) * Real.exp (-θ x) = _
  rw [hx,Real.inner_apply,map_smul,smul_apply,smul_eq_mul]
  unfold f
  ring

theorem scalar_test_pair [PreconnectedSpace X] (hθ : ContMDiff Iᵣ R ∞ θ)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (cV : HasCompactSupport V)
    (hC : 0 ≤ C)
    (hi : ∀ x, g.inner x (V x) (V x) * Real.exp (-θ x) ≤ C)
    (he : ∀ x, energy K V V x * Real.exp (-θ x) ≤ C)
    (u : H1Zero D Ω)
    (hW : ContMDiff Iᵣ IT ∞ (T% W)) (cW : HasCompactSupport W) :
    massPair g θ ((fun x => toL2 D Ω u x) • V) (weightedLaplacian K θ W)^2 ≤
      (4*C*‖u‖^2) * dirPair K θ W W := by
  induction u using Completion.induction_on with
  | hp =>
    exact isClosed_le ((scalar_pair_continuous g D hθ hV
      (weightedLaplacian_smooth K hθ hW)
      (weightedLaplacian_support K θ hW cW)).pow 2) (by fun_prop)
  | ih a =>
    let Z := (a : X → ℝ) • V
    have hs : ContMDiff Iᵣ IT ∞ (T% Z) := fun x => (a.smooth x).smul_section (hV x)
    have cz : HasCompactSupport Z :=
      HasCompactSupport.of_support_subset_isCompact cV.isCompact fun x hx =>
        subset_tsupport V fun hz => hx (by change a x • V x = 0; rw [hz,smul_zero])
    have hr : massPair g θ ((fun x => toL2 D Ω a x) • V) (weightedLaplacian K θ W) =
        massPair g θ Z (weightedLaplacian K θ W) := by
      rw [toL2_coe]
      apply integral_congr_ae
      filter_upwards [a.memLp.coeFn_toLp] with x hx
      have hh : (testToL2 D Ω a) x = a x := hx
      change g.inner x ((testToL2 D Ω a) x • V x) _ * _ = _
      rw [hh]
      rfl
    have hg : massPair g θ Z (weightedLaplacian K θ W) = (1/2)*dirPair K θ Z W :=
      green K hθ hs hW cW
    rw [hr,hg,Completion.norm_coe]
    have hc := (dirPair_cauchy K hθ hs cz hW cW).trans
      (mul_le_mul_of_nonneg_right (test_product_bound K hθ hV cV hC hi he a)
        (dirPair_nonneg K θ W))
    linarith only [hc,sq_nonneg (dirPair K θ Z W)]

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
