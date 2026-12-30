import KahlerRigidity.VectorEnergyDrift
import KahlerRigidity.VectorMass
import KahlerRigidity.WeightedLocalEnergy

/-!
# Weighted testing with a compactly supported vector field

After subtracting the weighted vector Laplacian from the scalar
resolvent test, all second derivatives of the test function cancel.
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

/-- A vector test after cancellation of its principal part. -/
def testRemainder (θ f : X → ℝ) (Z : TM) : TM :=
  (f - D.laplacian f) • Z - weightedLaplacian K θ (f • Z)

omit [MeasurableSpace X] [BorelSpace X] in
theorem testRemainder_eq (θ : X → ℝ) (hf : ContMDiff Iᵣ R ∞ f)
    (hZ : ContMDiff Iᵣ IT ∞ (T% Z)) :
    testRemainder K θ f Z = f • (Z - weightedLaplacian K θ Z) -
      (fun x => testDrift K θ Z x (D.gradient f x)) := by
  funext x
  rw [testRemainder,Pi.sub_apply,Pi.smul_apply',Pi.sub_apply,weightedLaplacian_smul K θ hf hZ]
  simp only [Pi.sub_apply,Pi.smul_apply',testDrift,LinearMap.coe_mk,AddHom.coe_mk,
    add_smul,neg_smul,sub_smul,smul_sub]
  abel

omit [BorelSpace X] in
theorem weighted_mul (θ f : X → ℝ) (Z : TM) :
    B.weighted θ (f • Z) = f • B.weighted θ Z := by
  funext x
  simp only [MeasurableFrame.weighted,Pi.smul_apply',coords_smul]
  exact smul_comm ..

omit [BorelSpace X] in
theorem weighted_norm_bound (hθ : Continuous θ)
    (hZ : ContMDiff Iᵣ IT ∞ (T% Z)) (cZ : HasCompactSupport Z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖B.weighted θ Z x‖^2 ≤ C := by
  let u := fun x => g.inner x (Z x) (Z x) * Real.exp (-θ x)
  have hi : ContMDiff Iᵣ R ∞ (fun x => g.inner x (Z x) (Z x)) :=
    fun x => (inner_reg g (Eventually.of_forall hZ) (Eventually.of_forall hZ)
      (x := x)).self_of_nhds
  have hs : HasCompactSupport u := by
    refine HasCompactSupport.of_support_subset_isCompact cZ.isCompact fun x hx =>
      subset_tsupport Z fun hz => hx ?_
    simp [u,hz]
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous (hi.continuous.mul hθ.neg.rexp)
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  rw [B.norm_weighted]
  exact (le_abs_self (u x)).trans ((hC x).trans (le_max_left _ _))

theorem testRemainder_mem (hθ : ContMDiff Iᵣ R ∞ θ)
    (hZ : ContMDiff Iᵣ IT ∞ (T% Z)) (cZ : HasCompactSupport Z) (hf : ContMDiff Iᵣ R ∞ f) :
    MemLp (B.weighted θ (testRemainder K θ f Z)) 2 g.volumeMeasure := by
  have hz : ContMDiff Iᵣ IT ∞ (T% (f • Z)) := fun x => (hf x).smul_section (hZ x)
  have hr := weightedLaplacian_smooth K hθ hz
  have hd := hf.sub (D.contMDiff_laplacian hf)
  exact B.weighted_mem hθ.continuous
    (fun x => ((hd x).smul_section (hZ x)).sub_section (hr x))
    (cZ.smul_left.sub (weightedLaplacian_support K θ hz cZ.smul_left))

theorem testRemainder_sq (hθ : ContMDiff Iᵣ R ∞ θ)
    (hZ : ContMDiff Iᵣ IT ∞ (T% Z)) (cZ : HasCompactSupport Z) (Ω : Set X) :
    ∃ M ≥ 0, ∀ w : EnergyTest D Ω,
      (∫ x, ‖B.weighted θ (testRemainder K θ w Z) x‖^2 ∂g.volumeMeasure) ≤ M * ‖w‖^2 := by
  have hz : ContMDiff Iᵣ IT ∞ (T% (Z - weightedLaplacian K θ Z)) :=
    fun x => (hZ x).sub_section (weightedLaplacian_smooth K hθ hZ x)
  obtain ⟨C,hC,h₀⟩ := weighted_norm_bound B hθ.continuous hz
    (cZ.sub (weightedLaplacian_support K θ hZ cZ))
  obtain ⟨A,hA,h₁⟩ := drift_bound K hθ hZ cZ
  refine ⟨2 * (C + A), by positivity, fun w => ?_⟩
  have hm := testRemainder_mem K B hθ hZ cZ w.smooth
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  rw [EnergyTest.norm_sq,energyInner,← integral_add (w.integrable_mul w)
    (w.integrable_gradient w),← integral_const_mul]
  apply integral_mono hi (((w.integrable_mul w).add (w.integrable_gradient w)).const_mul _)
  intro x
  rw [testRemainder_eq K θ w.smooth hZ, B.weighted_sub,weighted_mul]
  let a := B.weighted θ (Z - weightedLaplacian K θ Z) x
  let b := B.weighted θ (fun y => testDrift K θ Z y (D.gradient w y)) x
  change ‖w x • a - b‖^2 ≤ 2 * (C + A) * (w x * w x + g.inner x (D.gradient w x) (D.gradient w x))
  have hb : ‖b‖^2 ≤ A * g.inner x (D.gradient w x) (D.gradient w x) := by
    unfold b
    rw [B.norm_weighted]
    exact h₁ x _
  have ha : ‖w x • a‖^2 ≤ C * (w x * w x) := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← pow_two,mul_comm]
    exact mul_le_mul_of_nonneg_right (h₀ x) (sq_nonneg _)
  have hg : 0 ≤ g.inner x (D.gradient w x) (D.gradient w x) := by
    by_cases hv : D.gradient w x = 0
    · simp [hv]
    exact (g.pos _ _ hv).le
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (w x • a) b) 2).trans ?_
  nlinarith only [ha,hb,sq_nonneg (‖w x • a‖ - ‖b‖),mul_nonneg hC hg,
    mul_nonneg hA (mul_self_nonneg (w x))]



end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
