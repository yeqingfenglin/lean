import KahlerRigidity.WeightedSolution

/-!
# Localizing the weighted weak equation

In the difference of the localized test operator and its principal
part the second derivatives of the test cancel. A compactly supported
coefficient bounds the remainder by the first-order energy.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open PoincareMT PoincareMT.LeviCivitaData.Dirichlet
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} {Ω : Set X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)

variable (K : ParallelComplexStructure D)

omit [MeasurableSpace X] [BorelSpace X] in
theorem gradient_zero_function (D : LeviCivitaData g) (x : X) :
    D.gradient 0 x = 0 := by
  simpa using! gradient_const_mul D 0 (fun _ => (0:ℝ)) x

omit [MeasurableSpace X] [BorelSpace X] in
theorem laplacian_zero_function (D : LeviCivitaData g) (x : X) :
    D.laplacian 0 x = 0 := by
  simpa using! D.laplacian_const_mul 0 (fun _ => (0:ℝ)) x

omit [MeasurableSpace X] [BorelSpace X] in
theorem weightedLaplacian_imaginary (φ : X → ℝ) {a : X → ℝ}
    (ha : ContMDiff Iᵣ R ∞ a) (x : X) :
    weightedLaplacian K φ 0 a x = Complex.I * weightedLaplacian K φ a 0 x := by
  have hz : ContMDiff Iᵣ R ∞ (0 : X → ℝ) := contMDiff_const
  apply Complex.ext
  · rw [Complex.mul_re,weightedLaplacian_re K φ hz ha,weightedLaplacian_im K φ ha hz]
    simp [dbar,gradient_zero_function,laplacian_zero_function]
  · rw [Complex.mul_im,weightedLaplacian_im K φ hz ha,weightedLaplacian_re K φ ha hz]
    simp [dbar,gradient_zero_function,K.sq]

/-- Error term in a localized resolvent test. -/
def testError (φ χ w : X → ℝ) (x : X) : ℂ :=
  halfWeight φ x • (↑(χ x * (w x - D.laplacian w x)) -
    weightedLaplacian K φ (fun y => χ y * w y) 0 x)

omit [MeasurableSpace X] [BorelSpace X] in
theorem testError_components (φ : X → ℝ) {χ w : X → ℝ}
    (hχ : ContMDiff Iᵣ R ∞ χ) (hw : ContMDiff Iᵣ R ∞ w) (x : X) :
    (testError K φ χ w x).re = halfWeight φ x *
      (χ x * w x + w x * D.laplacian χ x +
        2 * g.inner x (D.gradient χ x) (D.gradient w x) -
        mvfderiv Iᵣ φ x (D.gradient (fun y => χ y * w y) x)) ∧
    (testError K φ χ w x).im = halfWeight φ x *
      mvfderiv Iᵣ φ x (K.J x (D.gradient (fun y => χ y * w y) x)) := by
  have hz : ContMDiff Iᵣ R ∞ (0 : X → ℝ) := contMDiff_const
  have h : ContMDiff Iᵣ R ∞ (fun y => χ y * w y) := hχ.mul hw
  simp only [testError,Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,weightedLaplacian_re K φ h hz,
    weightedLaplacian_im K φ h hz,dbar,gradient_zero_function,map_zero,add_zero,
    laplacian_zero_function,D.laplacian_mul hχ hw]
  constructor <;> ring

def errorCoefficient (D : LeviCivitaData g) (φ χ : X → ℝ) (x : X) : ℝ :=
  halfWeight φ x * (|χ x| + |D.laplacian χ x| +
    2 * g.tangentNorm x (D.gradient χ x) +
    2 * g.tangentNorm x (D.gradient φ x) *
      (|χ x| + g.tangentNorm x (D.gradient χ x)))

omit [MeasurableSpace X] [BorelSpace X] in
theorem testError_le (φ : X → ℝ) {χ w : X → ℝ}
    (hχ : ContMDiff Iᵣ R ∞ χ) (hw : ContMDiff Iᵣ R ∞ w) (x : X) :
    ‖testError K φ χ w x‖ ≤ errorCoefficient D φ χ x *
      (|w x| + g.tangentNorm x (D.gradient w x)) := by
  let _ : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let v := D.gradient (fun y => χ y * w y) x
  have hv : ‖v‖ ≤ |χ x| * ‖D.gradient w x‖ + |w x| * ‖D.gradient χ x‖ := by
    dsimp [v]
    rw [D.gradient_mul ((hχ x).mdifferentiableAt (by simp))
      ((hw x).mdifferentiableAt (by simp))]
    simpa only [norm_smul,Real.norm_eq_abs] using
      norm_add_le (χ x • D.gradient w x) (w x • D.gradient χ x)
  have hj : g.tangentNorm x (K.J x v) = ‖v‖ := by
    change Real.sqrt (g.inner x (K.J x v) (K.J x v)) =
      Real.sqrt (g.inner x v v)
    rw [K.isometry]
  have h₁ := D.abs_mvfderiv_le_gradient_norm φ x v
  have h₂ := D.abs_mvfderiv_le_gradient_norm φ x (K.J x v)
  rw [hj] at h₂
  have hd : |mvfderiv Iᵣ φ x v| + |mvfderiv Iᵣ φ x (K.J x v)| ≤
      2 * ‖D.gradient φ x‖ * (|χ x| * ‖D.gradient w x‖ + |w x| * ‖D.gradient χ x‖) := by
    refine (add_le_add h₁ h₂).trans ?_
    change ‖D.gradient φ x‖ * ‖v‖ + ‖D.gradient φ x‖ * ‖v‖ ≤ _
    rw [← two_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  obtain ⟨hr,hi⟩ := testError_components K φ hχ hw x
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [hr,hi,abs_mul,abs_mul (halfWeight φ x),abs_of_pos (halfWeight_pos φ x),
    ← mul_add,errorCoefficient,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (halfWeight_pos _ _).le
  let p := χ x * w x + w x * D.laplacian χ x
  let q := 2 * g.inner x (D.gradient χ x) (D.gradient w x)
  have hp : |p| ≤ |χ x| * |w x| + |w x| * |D.laplacian χ x| := by
    simpa only [abs_mul] using abs_add_le (χ x * w x) (w x * D.laplacian χ x)
  have hq : |q| ≤ 2 * ‖D.gradient χ x‖ * ‖D.gradient w x‖ := by
    unfold q
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (D.gradient χ x) (D.gradient w x)) (by norm_num)
  refine (add_le_add (abs_sub _ _) (le_refl _)).trans ?_
  have hbase := (abs_add_le p q).trans (add_le_add hp hq)
  change |p + q| + |mvfderiv Iᵣ φ x v| + |mvfderiv Iᵣ φ x (K.J x v)| ≤
    (|χ x| + |D.laplacian χ x| + 2 * ‖D.gradient χ x‖ +
      2 * ‖D.gradient φ x‖ * (|χ x| + ‖D.gradient χ x‖)) * (|w x| + ‖D.gradient w x‖)
  rw [add_assoc]
  refine (add_le_add hbase hd).trans ?_
  nlinarith [mul_nonneg (abs_nonneg (χ x)) (norm_nonneg (D.gradient w x)),
    mul_nonneg (abs_nonneg (D.laplacian χ x)) (norm_nonneg (D.gradient w x)),
    mul_nonneg (norm_nonneg (D.gradient χ x)) (abs_nonneg (w x)),
    mul_nonneg (norm_nonneg (D.gradient φ x))
      (mul_nonneg (abs_nonneg (χ x)) (abs_nonneg (w x))),
    mul_nonneg (norm_nonneg (D.gradient φ x))
      (mul_nonneg (norm_nonneg (D.gradient χ x)) (norm_nonneg (D.gradient w x)))]

omit [MeasurableSpace X] [BorelSpace X] in
theorem errorCoefficient_bounded (D : LeviCivitaData g) {φ χ : X → ℝ}
    (hφ : ContMDiff Iᵣ R ∞ φ) (hχ : ContMDiff Iᵣ R ∞ χ) (cχ : HasCompactSupport χ) :
    ∃ M ≥ 0, ∀ x, errorCoefficient D φ χ x ≤ M := by
  have hgrad : HasCompactSupport (fun x => g.tangentNorm x (D.gradient χ x)) := by
    refine HasCompactSupport.of_support_subset_isCompact cχ (fun x hx => ?_)
    by_contra hn
    apply hx
    dsimp only
    rw [D.gradient_eq_zero_of_notMem_tsupport hn]
    change Real.sqrt (g.inner x 0 0) = 0
    simp
  have hca := cχ.abs
  have hs : HasCompactSupport (errorCoefficient D φ χ) :=
    (((hca.add (D.hasCompactSupport_laplacian cχ).abs).add hgrad.mul_left).add
      (hca.add hgrad).mul_left).mul_left
  have hcont : Continuous (errorCoefficient D φ χ) := by
    unfold errorCoefficient
    have hc : Continuous (fun x => g.tangentNorm x (D.gradient χ x)) :=
      (D.continuous_inner_gradient hχ hχ).sqrt
    have hp : Continuous (fun x => g.tangentNorm x (D.gradient φ x)) :=
      (D.continuous_inner_gradient hφ hφ).sqrt
    have h := D.continuous_laplacian hχ
    have he := halfWeight_continuous hφ.continuous
    have hχ' := hχ.continuous
    fun_prop
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hcont
  exact ⟨|M|,abs_nonneg _,fun x =>
    (le_abs_self _).trans ((hM x).trans (le_abs_self _))⟩


end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
