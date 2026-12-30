import KahlerRigidity.VectorHolomorphicScalar
import KahlerRigidity.VectorHolomorphicDerivative

/-!
# Testing a weakly holomorphic vector field against scalar functions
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

variable {V W A : (y : X) → TangentSpace (𝓡 m) y} {θ : X → ℝ} {x : X}

variable {a b : X → ℝ} {Ω : Set X}

section
open UniformWeight

/-- The field representing the scalar adjoint pairing applied to a
derivative. The exponential cancels the vector mass density. -/
def actionTest (θ a b : X → ℝ) (W : TM) : TM :=
  (Real.exp ∘ θ) • (adjoint D (fun _ => 0) W • D.gradient a -
    adjoint D (fun _ => 0) (K.rotate W) • D.gradient b)

omit [MeasurableSpace X] [BorelSpace X] in
theorem actionTest_smooth (hθ : ContMDiff Iᵣ R ∞ θ)
    (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b)
    (hW : ContMDiff Iᵣ IT ∞ (T% W)) :
    ContMDiff Iᵣ IT ∞ (T% (actionTest K θ a b W)) := by
  intro x
  have he : ContMDiffAt Iᵣ R ∞ (Real.exp ∘ θ) x :=
    Real.contDiff_exp.contDiffAt.comp_contMDiffAt (hθ x)
  have h0 : ContMDiff Iᵣ R ∞ (fun _ : X => (0:ℝ)) := contMDiff_const
  exact he.smul_section (((adjoint_smooth D h0 hW x).smul_section
    (D.contMDiff_gradient ha x)).sub_section
    ((adjoint_smooth D h0 (rotate_smooth K hW) x).smul_section (D.contMDiff_gradient hb x)))

omit [MeasurableSpace X] [BorelSpace X] in
theorem actionTest_support (θ a b : X → ℝ)
    (hW : ContMDiff Iᵣ IT ∞ (T% W)) (cW : HasCompactSupport W) :
    HasCompactSupport (actionTest K θ a b W) :=
  ((adjoint_support D _ hW cW).smul_right.sub
    (adjoint_support D _ (rotate_smooth K hW) (rotate_support K cW)).smul_right).smul_left

theorem massPair_actionTest (θ a b : X → ℝ) (W V : TM) :
    massPair g θ V (actionTest K θ a b W) = pairing K (fun _ => 0) W
      (fun x => mvfderiv Iᵣ a x (V x)) (fun x => mvfderiv Iᵣ b x (V x)) := by
  apply integral_congr_ae
  filter_upwards with x
  simp only [actionTest,Pi.smul_apply',Pi.sub_apply,map_smul,map_sub,smul_eq_mul,
    Function.comp_apply,g.symm x (V x) (D.gradient a x),g.symm x (V x) (D.gradient b x),
    D.inner_gradient,neg_zero,Real.exp_zero,mul_one]
  rw [mul_right_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero]
  ring

variable [PreconnectedSpace X]

theorem WeakHolomorphic.pairing (hθ : ContMDiff Iᵣ R ∞ θ)
    (hweak : WeakHolomorphic K θ V) (ho : IsOpen Ω)
    (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b)
    (hcr : CRPair K Ω a b) (hW : ContMDiff Iᵣ IT ∞ (T% W))
    (cW : HasCompactSupport W) (sW : tsupport W ⊆ Ω) :
    UniformWeight.pairing K (fun _ => 0) W
      (fun x => mvfderiv Iᵣ a x (V x)) (fun x => mvfderiv Iᵣ b x (V x)) = 0 := by
  let E := fun x => (g.inner x (D.gradient a x) (D.gradient a x) *
    g.inner x (W x) (W x)) * Real.exp (θ x)
  have hE : Integrable E g.volumeMeasure := by
    have hi (Z : TM) (hZ : ContMDiff Iᵣ IT ∞ (T% Z)) :
        ContMDiff Iᵣ R ∞ (fun y => g.inner y (Z y) (Z y)) :=
      fun y => (inner_reg g (Eventually.of_forall hZ) (Eventually.of_forall hZ)
        (x := y)).self_of_nhds
    apply (((hi _ (D.contMDiff_gradient ha)).continuous.mul
      (hi W hW).continuous).mul hθ.continuous.rexp).integrable_of_hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact cW.isCompact fun x hx =>
      subset_tsupport W fun hz => hx ?_
    simp [hz]
  have hn (x : X) : 0 ≤ E x := mul_nonneg
    (mul_nonneg (inner_nonneg g x _) (inner_nonneg g x _)) (Real.exp_pos _).le
  rw [← massPair_actionTest K θ a b W V]
  refine hweak _ (actionTest_smooth K hθ ha hb hW) (actionTest_support K _ _ _ hW cW)
    _ (integral_nonneg (μ := g.volumeMeasure) hn) ?_
  intro A hA cA
  have hf {f : X → ℝ} (h : ContMDiff Iᵣ R ∞ f) :
      ContMDiff Iᵣ R ∞ (fun x => mvfderiv Iᵣ f x (A x)) :=
    fun x => LeviCivitaData.contMDiffAt_mvfderiv_apply (h x) (hA x)
  have h0 : ContMDiff Iᵣ R ∞ (fun _ : X => (0:ℝ)) := contMDiff_const
  rw [massPair_actionTest,pairing_form K h0 (hf ha) (hf hb) hW cW]
  apply cost_cauchy hE (integrable_energy K hθ hA hA cA)
    (integrable_inner g h0 (UniformWeight.dbar_smooth K (hf ha) (hf hb)) hW cW)
    hn (fun x => mul_nonneg (energy_nonneg K A x) (Real.exp_pos _).le)
  intro x
  simp only [neg_zero,Real.exp_zero,mul_one]
  by_cases hx : x ∈ Ω
  · rw [dbar_action K ho ha hb hcr hA hx]
    unfold E
    rw [mul_mul_mul_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
    exact dbar_action_bound K A x _ _
  have hz : W x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (sW h)
  simp [E,hz]

end

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
