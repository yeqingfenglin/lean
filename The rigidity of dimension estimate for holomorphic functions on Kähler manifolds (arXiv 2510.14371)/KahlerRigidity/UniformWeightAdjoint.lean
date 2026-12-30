import KahlerRigidity.UniformWeightGreen

/-!
# Integration by parts for the weighted divergence

A finite chart partition of the scalar test gives Green's formula.
If the vector field has compact support, a smooth cutoff lets us test
the weighted adjoint against any smooth function.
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


theorem divergence_zero (D : LeviCivitaData g) {V : TM}
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) {x : X} (hx : x ∉ tsupport V) :
    divergence D V x = 0 := by
  have h := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hV x).mdifferentiableAt (by simp)) (Bundle.mdifferentiableAt_zeroSection ..)
    (by simp) (notMem_tsupport_iff_eventuallyEq.mp hx)
  have h' := h.trans (D.connection.isCovariantDerivativeOnUniv.zero (x := x))
  rw [divergence_eq_sum,h']
  simp

theorem adjoint_support (D : LeviCivitaData g) (φ : X → ℝ) {V : TM}
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (hc : HasCompactSupport V) :
    HasCompactSupport (adjoint D φ V) := by
  refine HasCompactSupport.of_support_subset_isCompact hc.isCompact fun x hx => ?_
  by_contra hn
  exact hx (by rw [adjoint,divergence_zero D hV hn,image_eq_zero_of_notMem_tsupport hn]; simp)

variable [MeasurableSpace X] [BorelSpace X]

theorem integrable_mul_divergence (D : LeviCivitaData g) {u : X → ℝ} {V : TM}
    (hu : ContMDiff Iᵣ R ∞ u) (hV : ContMDiff Iᵣ IT ∞ (T% V))
    (hc : HasCompactSupport u) :
    Integrable (fun x => u x * divergence D V x) g.volumeMeasure :=
  (hu.continuous.mul (divergence_smooth D hV).continuous).integrable_of_hasCompactSupport
    hc.mul_right

theorem integrable_inner_field (D : LeviCivitaData g) {u : X → ℝ} {V : TM}
    (hu : ContMDiff Iᵣ R ∞ u) (hV : ContMDiff Iᵣ IT ∞ (T% V))
    (hc : HasCompactSupport u) :
    Integrable (fun x => g.inner x (D.gradient u x) (V x)) g.volumeMeasure := by
  have h : ContMDiff Iᵣ R ∞ (fun x => g.inner x (D.gradient u x) (V x)) := fun x =>
    (inner_reg g (Eventually.of_forall (D.contMDiff_gradient hu))
      (Eventually.of_forall hV) (x := x)).self_of_nhds
  apply h.continuous.integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact hc.isCompact fun x hx => ?_
  by_contra hn
  exact hx (by dsimp only; rw [D.gradient_eq_zero_of_notMem_tsupport hn,map_zero]; rfl)

variable [PreconnectedSpace X]

theorem integral_mul_divergence (D : LeviCivitaData g) {u : X → ℝ} {V : TM}
    (hu : ContMDiff Iᵣ R ∞ u) (hV : ContMDiff Iᵣ IT ∞ (T% V))
    (hc : HasCompactSupport u) :
    (∫ x, u x * divergence D V x ∂g.volumeMeasure) =
      -(∫ x, g.inner x (D.gradient u x) (V x) ∂g.volumeMeasure) := by
  classical
  obtain ⟨K⟩ := g.nonempty_compactExhaustion
  let _ : SigmaCompactSpace X :=
    SigmaCompactSpace_iff_exists_compact_covering.mpr ⟨K,K.isCompact,K.iUnion_eq⟩
  obtain ⟨s,w,hw,hwc,hws,hsum⟩ := exists_finite_chart_decomposition hu hc
  have hlocal (i : X) :
      (∫ x, w i x * divergence D V x ∂g.volumeMeasure) =
        -(∫ x, g.inner x (D.gradient (w i) x) (V x) ∂g.volumeMeasure) :=
    integral_mul_divergence_of_tsupport_subset_chart D (chartAt H i).symm
      contMDiffOn_chart_symm contMDiffOn_chart (hw i) hV (hwc i) (hws i)
  have hgrad (x : X) : D.gradient u x = ∑ i ∈ s, D.gradient (w i) x := by
    rw [← funext hsum]
    exact D.gradient_finset_sum s w x (fun i _ => (hw i x).mdifferentiableAt (by simp))
  calc
    _ = ∫ x, ∑ i ∈ s, w i x * divergence D V x ∂g.volumeMeasure :=
      integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [← Finset.sum_mul,hsum])
    _ = ∑ i ∈ s, ∫ x, w i x * divergence D V x ∂g.volumeMeasure :=
      integral_finsetSum s (fun i _ => integrable_mul_divergence D (hw i) hV (hwc i))
    _ = -(∑ i ∈ s, ∫ x, g.inner x (D.gradient (w i) x) (V x) ∂g.volumeMeasure) := by
      simp only [hlocal,Finset.sum_neg_distrib]
    _ = -(∫ x, ∑ i ∈ s, g.inner x (D.gradient (w i) x) (V x) ∂g.volumeMeasure) := by
      rw [integral_finsetSum s (fun i _ => integrable_inner_field D (hw i) hV (hwc i))]
    _ = _ := congrArg Neg.neg
      (integral_congr_ae (Eventually.of_forall fun x => by rw [hgrad,map_sum,sum_apply]))

omit [MeasurableSpace X] [BorelSpace X] [PreconnectedSpace X] [IsManifold (𝓡 m) ∞ X] in
theorem weight_product_derivative {φ f : X → ℝ} (hφ : ContMDiff Iᵣ R ∞ φ)
    (hf : ContMDiff Iᵣ R ∞ f) (x : X) (v : TangentSpace Iᵣ x) :
    mvfderiv Iᵣ (fun z => f z * Real.exp (-φ z)) x v =
      (mvfderiv Iᵣ f x v - f x * mvfderiv Iᵣ φ x v) * Real.exp (-φ x) := by
  let p := fun z => -φ z
  have hp : MDifferentiableAt Iᵣ R p x := ((hφ x).neg).mdifferentiableAt (by simp)
  have he : DifferentiableAt ℝ Real.exp (p x) := Real.differentiableAt_exp
  have h : mvfderiv Iᵣ (Real.exp ∘ p) x v = Real.exp (-φ x) * (-mvfderiv Iᵣ φ x v) := by
    rw [mvfderiv_comp x he.mdifferentiableAt hp]
    simp only [ContinuousLinearMap.comp_apply,mvfderiv,mfderiv_eq_fderiv]
    rw [(Real.hasDerivAt_exp _).hasFDerivAt.fderiv]
    change mvfderiv Iᵣ p x v * Real.exp (p x) = _
    unfold p
    rw [mvfderiv_fun_neg,neg_apply,mul_comm]
    rfl
  change mvfderiv Iᵣ (fun z => f z * (Real.exp ∘ p) z) x v = _
  rw [mvfderiv_fun_mul ((hf x).mdifferentiableAt (by simp)) (he.mdifferentiableAt.comp x hp)]
  simp only [add_apply,smul_apply,smul_eq_mul,h,Function.comp_apply,p]
  ring

theorem integral_mul_adjoint (D : LeviCivitaData g) {u φ : X → ℝ} {V : TM}
    (hu : ContMDiff Iᵣ R ∞ u) (hφ : ContMDiff Iᵣ R ∞ φ)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (hc : HasCompactSupport V) :
    (∫ x, u x * adjoint D φ V x * Real.exp (-φ x) ∂g.volumeMeasure) =
      ∫ x, mvfderiv Iᵣ u x (V x) * Real.exp (-φ x) ∂g.volumeMeasure := by
  obtain ⟨K⟩ := g.nonempty_compactExhaustion
  let _ : SigmaCompactSpace X :=
    SigmaCompactSpace_iff_exists_compact_covering.mpr ⟨K,K.isCompact,K.iUnion_eq⟩
  obtain ⟨N,hN⟩ := K.exists_superset_of_isCompact hc.isCompact
  obtain ⟨χ,hzero,hone,-⟩ := exists_contMDiffMap_zero_one_of_isClosed
    (n := ⊤) Iᵣ isOpen_interior.isClosed_compl (K.isCompact (N+1)).isClosed
    (disjoint_compl_left_iff.mpr (K.subset_interior_succ (N+1)))
  have hχc : HasCompactSupport (χ : X → ℝ) :=
    HasCompactSupport.of_support_subset_isCompact (K.isCompact (N+1+1)) fun x hx =>
      Classical.byContradiction fun hn => hx (hzero (fun h => hn (interior_subset h)))
  let w := fun z => χ z * (u z * Real.exp (-φ z))
  have hc' : HasCompactSupport w := hχc.mul_right
  have he : ContMDiff Iᵣ R ∞ (fun z => Real.exp (-φ z)) :=
    fun z => Real.contDiff_exp.contDiffAt.comp_contMDiffAt ((hφ z).neg)
  have hw : ContMDiff Iᵣ R ∞ w := χ.contMDiff.mul (hu.mul he)
  let f := fun z => u z * adjoint D φ V z * Real.exp (-φ z)
  let h := fun z => mvfderiv Iᵣ u z (V z) * Real.exp (-φ z)
  have hf : Integrable f g.volumeMeasure := by
    apply ((hu.continuous.mul (adjoint_smooth D hφ hV).continuous).mul
      he.continuous).integrable_of_hasCompactSupport
    exact (adjoint_support D φ hV hc).mul_left.mul_right
  have ht : Integrable h g.volumeMeasure := by
    have hA : ContMDiff Iᵣ R ∞ (fun z => mvfderiv Iᵣ u z (V z)) :=
      fun z => LeviCivitaData.contMDiffAt_mvfderiv_apply (hu z) (hV z)
    apply (hA.continuous.mul he.continuous).integrable_of_hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact hc.isCompact fun z hz => ?_
    by_contra hn
    exact hz (by simp [image_eq_zero_of_notMem_tsupport hn])
  have hpoint : ∀ z, w z * divergence D V z + g.inner z (D.gradient w z) (V z) = h z - f z := by
    intro z
    rw [D.inner_gradient]
    by_cases hz : z ∈ tsupport V
    · have hgerm : w =ᶠ[𝓝 z] fun y => u y * Real.exp (-φ y) := by
        filter_upwards [isOpen_interior.mem_nhds (K.subset_interior_succ N (hN hz))] with y hy
        unfold w
        rw [hone (interior_subset hy),Pi.one_apply,one_mul]
      rw [Poincare.mvfderiv_eq_of_eventuallyEq hgerm,hgerm.eq_of_nhds,
        weight_product_derivative hφ hu]
      unfold f h adjoint
      ring
    · simp [h,f,adjoint,divergence_zero D hV hz,image_eq_zero_of_notMem_tsupport hz]
  have hint := integral_congr_ae (μ := g.volumeMeasure)
    (f := fun z => w z * divergence D V z + g.inner z (D.gradient w z) (V z))
    (g := fun z => h z - f z) (Eventually.of_forall hpoint)
  rw [integral_add (integrable_mul_divergence D hw hV hc') (integrable_inner_field D hw hV hc'),
    integral_mul_divergence D hw hV hc',neg_add_cancel,integral_sub ht hf] at hint
  exact (sub_eq_zero.mp hint.symm).symm

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
