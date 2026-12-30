import KahlerRigidity.UniformWeightAdjoint
import KahlerRigidity.UniformWeightSquare

/-!
# Weighted basic estimate on compact scalar tests

On a Kähler manifold of nonnegative Ricci curvature, the squared norm
of the weighted scalar Laplacian controls the weighted Levi form in
the direction of the antiholomorphic gradient. The proof uses only
real covariant differentiation, the divergence theorem and the
nonnegative square of the symmetric part isolated in UniformWeightSquare.
No positivity or nondegeneracy of the weight is necessary here.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000

open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => (EuclideanSpace ℝ (Fin m))
set_option quotPrecheck false in
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
set_option quotPrecheck false in
local notation "IT" => ((𝓡 m).prod 𝓘(ℝ, H))


def residual (D : LeviCivitaData g) (φ : X → ℝ) (V : TM) (x : X) : ℝ :=
  mvfderiv Iᵣ (adjoint D φ V) x (V x) -
    adjoint D φ (D.covariantDerivativeOnFields V V) x

theorem residual_identity (D : LeviCivitaData g) {φ : X → ℝ} {V : TM}
    (hφ : ContMDiff Iᵣ R ∞ φ) (hV : ContMDiff Iᵣ IT ∞ (T% V)) (x : X) :
    residual D φ V x =
      D.hessian φ x (V x) (V x) +
      LinearMap.trace ℝ _ ((D.connection V x).toLinearMap * (D.connection V x).toLinearMap) +
      D.ricci x (V x) (V x) := by
  have h := hessian_direction D (x := x) (A := V) (F := φ)
    (Eventually.of_forall hV) (Eventually.of_forall hφ)
  have hv : ContMDiff Iᵣ R ∞ (fun y => mvfderiv Iᵣ φ y (V y)) :=
    fun y => LeviCivitaData.contMDiffAt_mvfderiv_apply (hφ y) (hV y)
  have hd := divergence_smooth D hV
  unfold residual adjoint
  rw [divergence_commute D hV,mvfderiv_fun_add
    ((hd x).neg.mdifferentiableAt (by simp)) ((hv x).mdifferentiableAt (by simp)),
    mvfderiv_fun_neg,add_apply,neg_apply,h]
  unfold LeviCivitaData.covariantDerivativeOnFields
  ring

theorem residual_pair {φ a b : X → ℝ} (hφ : ContMDiff Iᵣ R ∞ φ)
    (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b)
    (hr : ∀ x v, 0 ≤ D.ricci x v v) (x : X) :
    K.planeTrace φ x (dbar K a b x) ≤
      residual D φ (dbar K a b) x + residual D φ (K.rotate (dbar K a b)) x := by
  have hV := dbar_smooth K ha hb
  rw [residual_identity D hφ hV,residual_identity D hφ (rotate_smooth K hV)]
  let V := dbar K a b
  change D.hessian φ x (V x) (V x) +
    D.hessian φ x (K.rotate V x) (K.rotate V x) ≤ _
  linarith only [trace_pair_nonnegative K ha hb x,hr x (V x),hr x (K.rotate V x)]

variable [MeasurableSpace X] [BorelSpace X]

theorem integrable_paired (g : RiemannianMetric m X) {φ u : X → ℝ} {V : TM}
    (hφ : ContMDiff Iᵣ R ∞ φ) (hu : ContMDiff Iᵣ R ∞ u)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (hc : HasCompactSupport V) :
    Integrable (fun x => mvfderiv Iᵣ u x (V x) * Real.exp (-φ x)) g.volumeMeasure := by
  have hf : ContMDiff Iᵣ R ∞ (fun y => mvfderiv Iᵣ u y (V y)) :=
    fun y => LeviCivitaData.contMDiffAt_mvfderiv_apply (hu y) (hV y)
  apply (hf.continuous.mul hφ.continuous.neg.rexp).integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact hc.isCompact fun z hz => ?_
  by_contra hn
  exact hz (by simp [image_eq_zero_of_notMem_tsupport hn])

theorem integrable_adjoint_square (D : LeviCivitaData g) {φ : X → ℝ} {V : TM}
    (hφ : ContMDiff Iᵣ R ∞ φ) (hV : ContMDiff Iᵣ IT ∞ (T% V)) (hc : HasCompactSupport V) :
    Integrable (fun x => adjoint D φ V x ^ 2 * Real.exp (-φ x)) g.volumeMeasure := by
  simp only [pow_two]
  have h := (adjoint_smooth D hφ hV).continuous
  exact ((h.mul h).mul hφ.continuous.neg.rexp).integrable_of_hasCompactSupport
    (adjoint_support D φ hV hc).mul_right.mul_right

theorem integrable_hessian_weight (D : LeviCivitaData g) {φ : X → ℝ} {V : TM}
    (hφ : ContMDiff Iᵣ R ∞ φ) (hV : ContMDiff Iᵣ IT ∞ (T% V)) (hc : HasCompactSupport V) :
    Integrable (fun x => D.hessian φ x (V x) (V x) * Real.exp (-φ x)) g.volumeMeasure := by
  have h : ContMDiff Iᵣ R ∞ (fun x => D.hessian φ x (V x) (V x)) := by
    simp_rw [D.hessian_eq_inner_connection_gradient (hφ _)]
    exact fun x => (inner_reg g (connection_reg D (Eventually.of_forall hV)
      (Eventually.of_forall (D.contMDiff_gradient hφ))) (Eventually.of_forall hV)
      (x := x)).self_of_nhds
  apply (h.continuous.mul hφ.continuous.neg.rexp).integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact hc.isCompact fun z hz => ?_
  by_contra hn
  exact hz (by simp [D.hessian_eq_inner_connection_gradient (hφ _),
    image_eq_zero_of_notMem_tsupport hn])

theorem integrable_levi_weight {φ : X → ℝ} {V : TM} (hφ : ContMDiff Iᵣ R ∞ φ)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (hc : HasCompactSupport V) :
    Integrable (fun x => K.planeTrace φ x (V x) * Real.exp (-φ x)) g.volumeMeasure := by
  simp only [planeTrace,add_mul]
  exact (integrable_hessian_weight D hφ hV hc).add
    (integrable_hessian_weight D hφ (rotate_smooth K hV) (rotate_support K hc))

variable [PreconnectedSpace X]

theorem residual_integral (D : LeviCivitaData g) {φ : X → ℝ} {V : TM}
    (hφ : ContMDiff Iᵣ R ∞ φ) (hV : ContMDiff Iᵣ IT ∞ (T% V)) (hc : HasCompactSupport V) :
    Integrable (fun x => residual D φ V x * Real.exp (-φ x)) g.volumeMeasure ∧
    (∫ x, residual D φ V x * Real.exp (-φ x) ∂g.volumeMeasure) =
      ∫ x, adjoint D φ V x ^2 * Real.exp (-φ x) ∂g.volumeMeasure := by
  let W := D.covariantDerivativeOnFields V V
  have hw : ContMDiff Iᵣ IT ∞ (T% W) :=
    fun x => D.contMDiffAt_covariantDerivativeOnFields (hV x) (hV x)
  have hwc : HasCompactSupport W := by
    refine HasCompactSupport.of_support_subset_isCompact hc.isCompact fun z hz => ?_
    by_contra hn
    exact hz (by simp [W,LeviCivitaData.covariantDerivativeOnFields,
      image_eq_zero_of_notMem_tsupport hn])
  have hw' : Integrable (fun z => adjoint D φ W z * Real.exp (-φ z)) g.volumeMeasure :=
    ((adjoint_smooth D hφ hw).continuous.mul hφ.continuous.neg.rexp).integrable_of_hasCompactSupport
      (adjoint_support D φ hw hwc).mul_right
  have h := integral_mul_adjoint D (u := fun _ => 1) contMDiff_const hφ hw hwc
  simp only [one_mul,mvfderiv_const,zero_apply,zero_mul,integral_zero] at h
  have hv := adjoint_smooth D hφ hV
  have hi := integrable_paired g hφ hv hV hc
  simp only [residual,sub_mul]
  refine ⟨hi.sub hw',?_⟩
  rw [integral_sub hi hw',h,sub_zero,← integral_mul_adjoint D hv hφ hV hc]
  simp only [pow_two]

/-- The weighted basic estimate for compact scalar tests. -/
theorem basic_estimate {φ a b : X → ℝ} (hφ : ContMDiff Iᵣ R ∞ φ)
    (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b)
    (ca : HasCompactSupport a) (cb : HasCompactSupport b)
    (hr : ∀ x v, 0 ≤ D.ricci x v v) :
    (∫ x, K.planeTrace φ x (dbar K a b x) * Real.exp (-φ x) ∂g.volumeMeasure) ≤
      ∫ x, ‖weightedLaplacian K φ a b x‖^2 * Real.exp (-φ x) ∂g.volumeMeasure := by
  have hV := dbar_smooth K ha hb
  have hW := rotate_smooth K hV
  have hc := dbar_support K ca cb
  have hw := rotate_support K hc
  obtain ⟨hi,he⟩ := residual_integral D hφ hV hc
  obtain ⟨hi',he'⟩ := residual_integral D hφ hW hw
  have hh := integral_mono (integrable_levi_weight K hφ hV hc) (hi.add hi')
    (fun x => (mul_le_mul_of_nonneg_right (residual_pair K hφ ha hb hr x)
      (Real.exp_pos (-φ x)).le).trans_eq (add_mul _ _ _))
  simp only [Pi.add_apply] at hh
  rw [integral_add hi hi',he,he'] at hh
  simp only [weightedLaplacian_norm,add_mul]
  exact hh.trans_eq (integral_add (integrable_adjoint_square D hφ hV hc)
    (integrable_adjoint_square D hφ hW hw)).symm

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
