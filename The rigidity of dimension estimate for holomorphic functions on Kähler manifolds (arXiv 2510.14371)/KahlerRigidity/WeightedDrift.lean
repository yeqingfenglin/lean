import KahlerRigidity.WeightedCommutator

/-!
# Energy control of the first-order localization error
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

theorem testError_memLp {φ χ : X → ℝ} (hφ : ContMDiff Iᵣ R ∞ φ)
    (hχ : ContMDiff Iᵣ R ∞ χ) (w : EnergyTest D Ω) :
    MemLp (testError K φ χ w) 2 g.volumeMeasure := by
  have hz : ContMDiff Iᵣ R ∞ (0 : X → ℝ) := contMDiff_const
  have hc := weightedLaplacian_smooth K hφ (hχ.mul w.smooth) hz
  have hs := weightedLaplacian_support K φ (hχ.mul w.smooth) hz
    w.hasCompactSupport.mul_left (by simp [HasCompactSupport])
  let T := fun x => (↑(χ x * (w x - D.laplacian w x)) : ℂ)
  have ht : Continuous T := Complex.continuous_ofReal.comp (hχ.continuous.mul
    (w.smooth.continuous.sub (D.continuous_laplacian w.smooth)))
  have hts : HasCompactSupport T := by
    have hs' : HasCompactSupport (fun x => χ x * (w x - D.laplacian w x)) :=
      (w.hasCompactSupport.sub (D.hasCompactSupport_laplacian w.hasCompactSupport)).mul_left
    refine hs'.mono ?_
    intro x hx
    exact fun hu => hx (Complex.ofReal_eq_zero.mpr hu)
  exact ((halfWeight_continuous hφ.continuous).smul (ht.sub hc.continuous)).memLp_of_hasCompactSupport (hts.sub hs).smul_left

theorem testError_sq {φ χ : X → ℝ} (hφ : ContMDiff Iᵣ R ∞ φ)
    (hχ : ContMDiff Iᵣ R ∞ χ) (cχ : HasCompactSupport χ) (Ω : Set X) :
    ∃ M ≥ 0, ∀ w : EnergyTest D Ω,
      (∫ x, ‖testError K φ χ w x‖^2 ∂g.volumeMeasure) ≤ M * ‖w‖^2 := by
  obtain ⟨B,hB,hbound⟩ := errorCoefficient_bounded D hφ hχ cχ
  refine ⟨B^2 * 2,by positivity,fun w => ?_⟩
  have hm := testError_memLp K hφ hχ w
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  rw [EnergyTest.norm_sq,energyInner,← integral_add (w.integrable_mul w)
    (w.integrable_gradient w),← integral_const_mul]
  apply integral_mono hi (((w.integrable_mul w).add (w.integrable_gradient w)).const_mul _)
  intro x
  let _ : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hb : ‖testError K φ χ w x‖ ≤ B * (|w x| + ‖D.gradient w x‖) :=
    (testError_le K φ hχ w.smooth x).trans
      (mul_le_mul_of_nonneg_right (hbound x) (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)))
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
  change (B * (|w x| + ‖D.gradient w x‖))^2 ≤
    B^2 * 2 * (w x * w x + ⟪D.gradient w x,D.gradient w x⟫_ℝ)
  rw [mul_pow,mul_assoc,real_inner_self_eq_norm_sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith [sq_nonneg (|w x| - ‖D.gradient w x‖),sq_abs (w x)]

section Pair

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f h : Y → ℂ}

theorem real_pair_integrable (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) :
    Integrable (fun x => ⟪f x,h x⟫_ℝ) μ := by
  have hi := L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hh.toLp h)
  apply hi.congr
  filter_upwards [hf.coeFn_toLp,hh.coeFn_toLp] with x hx hy using congrArg₂ _ hx hy

theorem real_pair_sq (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) :
    (∫ x, ⟪f x,h x⟫_ℝ ∂μ)^2 ≤ ‖hf.toLp f‖^2 * ∫ x, ‖h x‖^2 ∂μ := by
  have he : (∫ x, ⟪f x,h x⟫_ℝ ∂μ) = ⟪hf.toLp f,hh.toLp h⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hh.coeFn_toLp] with x hx hy using (congrArg₂ _ hx hy).symm
  have hn : (∫ x, ‖h x‖^2 ∂μ) = ‖hh.toLp h‖^2 := by
    rw [norm_sq_integral]
    exact integral_congr_ae (hh.coeFn_toLp.mono fun x hx => by simp [hx])
  rw [he,hn,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _

end Pair

/-- An unweighted $L^2$ vector obtained from a weak solution. -/
theorem weighted_memLp {φ : X → ℝ} {H : X → ℂ} (hφ : Continuous φ)
    (h : WeakSolution K φ H) :
    MemLp (fun x => halfWeight φ x • H x) 2 g.volumeMeasure := by
  apply (memLp_two_iff_integrable_sq_norm (f := fun x => halfWeight φ x • H x)
    ((halfWeight_continuous hφ).aestronglyMeasurable.smul h.measurable)).mpr
  change Integrable (fun x => ‖halfWeight φ x • H x‖^2) g.volumeMeasure
  simp_rw [halfWeight_norm]
  exact h.integrable

/-- Testing against the real equation is enough for the real component.
Its imaginary companion is obtained by rotation. -/
def RealTestEquation (φ : X → ℝ) (u : X → ℂ) : Prop :=
  ∀ a : X → ℝ, ContMDiff Iᵣ R ∞ a → HasCompactSupport a →
    (∫ x, ⟪u x,halfWeight φ x • weightedLaplacian K φ a 0 x⟫_ℝ ∂g.volumeMeasure) = 0

/-- Testing in a fixed open neighborhood, used before removing a boundary cutoff. -/
def RealTestEquationOn (Ω : Set X) (φ : X → ℝ) (u : X → ℂ) : Prop :=
  ∀ a : X → ℝ, ContMDiff Iᵣ R ∞ a → HasCompactSupport a → tsupport a ⊆ Ω →
    (∫ x, ⟪u x,halfWeight φ x • weightedLaplacian K φ a 0 x⟫_ℝ ∂g.volumeMeasure) = 0

theorem realTest_both {φ : X → ℝ} {H : X → ℂ} (h : WeakSolution K φ H) :
    RealTestEquation K φ (fun x => halfWeight φ x • H x) ∧
    RealTestEquation K φ (fun x => halfWeight φ x • (-Complex.I * H x)) := by
  have hz : ContMDiff Iᵣ R ∞ (0 : X → ℝ) := contMDiff_const
  have cz : HasCompactSupport (0 : X → ℝ) := by simp [HasCompactSupport]
  constructor
  · intro a ha ca
    simp_rw [halfWeight_inner]
    exact h.equation a 0 ha hz ca cz
  · intro a ha ca
    have hi (x y : ℂ) : ⟪-Complex.I * x,y⟫_ℝ = ⟪x,Complex.I * y⟫_ℝ := by
      simp [Complex.inner,Complex.mul_re]
      ring
    simp_rw [halfWeight_inner,hi,← weightedLaplacian_imaginary K φ ha]
    exact h.equation 0 a hz ha cz ca

theorem error_pairing {φ χ : X → ℝ} (hφ : ContMDiff Iᵣ R ∞ φ)
    (hχ : ContMDiff Iᵣ R ∞ χ) {u : X → ℂ} (hu : MemLp u 2 g.volumeMeasure)
    (he : RealTestEquationOn K Ω φ u) (w : EnergyTest D Ω) :
    (∫ x, (χ x * halfWeight φ x * (u x).re) * (w x - D.laplacian w x) ∂g.volumeMeasure) =
      ∫ x, ⟪u x,testError K φ χ w x⟫_ℝ ∂g.volumeMeasure := by
  let a := fun x => χ x * w x
  have ha : ContMDiff Iᵣ R ∞ a := hχ.mul w.smooth
  have ca : HasCompactSupport a := w.hasCompactSupport.mul_left
  have hz : ContMDiff Iᵣ R ∞ (0 : X → ℝ) := contMDiff_const
  let A := fun x => halfWeight φ x • weightedLaplacian K φ a 0 x
  have hA : MemLp A 2 g.volumeMeasure :=
    ((halfWeight_continuous hφ.continuous).smul
      (weightedLaplacian_smooth K hφ ha hz).continuous).memLp_of_hasCompactSupport
        (weightedLaplacian_support K φ ha hz ca (by simp [HasCompactSupport])).smul_left
  have ht := testError_memLp K hφ hχ w
  have hzero : (∫ x, ⟪u x,A x⟫_ℝ ∂g.volumeMeasure) = 0 := by
    apply he a ha ca
    apply Subset.trans _ w.support_subset
    refine closure_minimal ?_ (isClosed_tsupport _)
    exact fun z hz => subset_tsupport _ (fun h => hz (by simp [a,h]))
  conv_rhs => rw [← add_zero (∫ x, ⟪u x,testError K φ χ w x⟫_ℝ ∂g.volumeMeasure),← hzero,
    ← integral_add (real_pair_integrable hu ht) (real_pair_integrable hu hA)]
  apply integral_congr_ae
  filter_upwards with x
  rw [← inner_add_right]
  unfold testError A a
  rw [← smul_add,sub_add_cancel,real_inner_smul_right]
  simp only [Complex.inner,Complex.conj_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring


end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
