import KahlerRigidity.DomainCauchy

/-!
# A weighted estimate with a boundary correction

The shifted basic estimate pays for a change in the adjoint weight.
Only the support of the dual test enters the curvature hypothesis.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

open UniformSpace PoincareMT.LeviCivitaData.Dirichlet
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {Ω : Set X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => (EuclideanSpace ℝ (Fin m))
set_option quotPrecheck false in
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
set_option quotPrecheck false in
local notation "IT" => ((𝓡 m).prod 𝓘(ℝ, H))


variable {φ β θ a b c d : X → ℝ}


variable [PreconnectedSpace X]

theorem pairing_cost {E : X → ℝ}
    (hθ : ContMDiff Iᵣ R ∞ θ) (hβ : ContMDiff Iᵣ R ∞ β)
    (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b)
    (hc : ContMDiff Iᵣ R ∞ c) (hd : ContMDiff Iᵣ R ∞ d)
    (ca : HasCompactSupport a) (cb : HasCompactSupport b)
    (hr : ∀ x v, 0 ≤ D.ricci x v v)
    (hE : Integrable E g.volumeMeasure) (hp : ∀ x, 0 ≤ E x)
    (hl : ∀ x ∈ tsupport (dbar K a b), ∀ v, 2 * planeEnergy K β x v ≤
      K.planeTrace (θ + β) x v)
    (he : ∀ x ∈ tsupport (dbar K a b), ∀ v,
      (g.inner x (dbar K c d x) v)^2 * Real.exp (-(θ x - β x)) ≤
        E x * (K.planeTrace (θ + β) x v - 2 * planeEnergy K β x v)) :
    (∫ x, ⟪(c x : ℂ) + Complex.I * d x,weightedLaplacian K θ a b x⟫_ℝ *
      Real.exp (-θ x) ∂g.volumeMeasure)^2 ≤
      (2 * ∫ x, E x ∂g.volumeMeasure) *
        ∫ x, ‖weightedLaplacian K θ a b x‖^2 * Real.exp (-(θ + β) x) ∂g.volumeMeasure := by
  rw [integral_inner_weightedLaplacian K hθ ha hb hc hd ca cb]
  let U := dbar K c d
  let V := dbar K a b
  let f := fun x => g.inner x (U x) (V x) * Real.exp (-θ x)
  let T := fun (w : X → ℝ) x => ‖weightedLaplacian K w a b x‖^2 * Real.exp (-(θ + β) x)
  let L := fun x => K.planeTrace (θ + β) x (V x) * Real.exp (-(θ + β) x)
  let G := fun x => L x + 2 * T θ x - T (θ + β) x
  have hU := dbar_smooth K hc hd
  have hV := dbar_smooth K ha hb
  have hv := dbar_support K ca cb
  have hshift : ContMDiff Iᵣ R ∞ (θ + β) := hθ.add hβ
  have hT : Integrable (T θ) g.volumeMeasure :=
    integrable_laplacian_sq K hθ hshift ha hb ca cb
  have hT' : Integrable (T (θ + β)) g.volumeMeasure :=
    integrable_laplacian_sq K hshift hshift ha hb ca cb
  have hL : Integrable L g.volumeMeasure := integrable_levi_weight K hshift hV hv
  have hG : Integrable G g.volumeMeasure := (hL.add (hT.const_mul 2)).sub hT'
  have hF : Integrable f g.volumeMeasure := by
    have hs : ContMDiff Iᵣ R ∞ (fun x => g.inner x (U x) (V x)) := fun x =>
      (inner_reg g (Eventually.of_forall hU) (Eventually.of_forall hV) (x := x)).self_of_nhds
    apply (hs.continuous.mul hθ.continuous.neg.rexp).integrable_of_hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact hv.isCompact ?_
    intro x hx
    by_contra hn
    exact hx (by simp [V,image_eq_zero_of_notMem_tsupport hn])
  have hpair (x : X) : 0 ≤ G x ∧ (f x)^2 ≤ E x * G x := by
    by_cases hx : x ∈ tsupport (dbar K a b)
    · have hlow : (K.planeTrace (θ + β) x (V x) - 2 * planeEnergy K β x (V x)) *
          Real.exp (-(θ + β) x) ≤ G x := by
        unfold G L T
        have hs := mul_le_mul_of_nonneg_right
          (weightedLaplacian_shift K hθ hβ a b x) (Real.exp_pos (-(θ+β) x)).le
        unfold V
        linarith only [hs]
      refine ⟨le_trans (mul_nonneg (sub_nonneg.mpr (hl x hx _)) (Real.exp_pos _).le) hlow,
        le_trans ?_ (mul_le_mul_of_nonneg_left hlow (hp x))⟩
      have heq : Real.exp (-θ x)^2 = Real.exp (-(θ x - β x)) * Real.exp (-(θ + β) x) := by
        rw [pow_two,← Real.exp_add,← Real.exp_add,Pi.add_apply]
        congr 1
        ring
      unfold f
      rw [mul_pow,heq,← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (he x hx (V x)) (Real.exp_pos _).le
    · have hz : V x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [G,L,T,f,hz,planeTrace,D.hessian_eq_inner_connection_gradient (hshift x),
        weightedLaplacian_eq_zero_off K _ ha hb hx]
  have hle : (∫ x, G x ∂g.volumeMeasure) ≤ 2 * ∫ x, T θ x ∂g.volumeMeasure := by
    have h₁ : Integrable (fun x => L x + 2*T θ x) g.volumeMeasure := hL.add (hT.const_mul _)
    have h₂ : (∫ x, L x ∂g.volumeMeasure) ≤ ∫ x, T (θ+β) x ∂g.volumeMeasure :=
      basic_estimate K hshift ha hb ca cb hr
    unfold G
    rw [integral_sub h₁ hT', integral_add hL (hT.const_mul _),integral_const_mul]
    linarith only [h₂]
  apply (cost_cauchy hE hG hF hp (fun x => (hpair x).1) (fun x => (hpair x).2)).trans
  rw [mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left hle (integral_nonneg hp)

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
