import KahlerRigidity.HolomorphicFlowAtlas

/-!
# The holomorphic action of two conjugate parallel gradients

Time in the first flow is the real part of the parameter. Time in the
second flow is its imaginary part. Differentiating both time and initial
point gives holomorphicity, including for varying initial points.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter VectorField PoincareMT PoincareMT.RiemannianMetric
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.ParallelTranslation

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {n d : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} {u v : X → ℝ}
  (U : ParallelTranslation D u) (V : ParallelTranslation D v)
  (K : Liu.ParallelComplexStructure D)
  [ChartedSpace (Fin d → ℂ) X]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]

local notation "I₀" => (𝓡 n)
local notation "I₁" => 𝓘(ℂ, Fin d → ℂ)
local notation "R" => 𝓘(ℝ, A)

/-- The first variation of a flow with varying initial point and time. -/
theorem varying_slice {F : A → X} {b : A → ℝ} {z : A}
    (hF : MDifferentiableAt R I₀ F z) (hb : DifferentiableAt ℝ b z) :
    MDifferentiableAt R I₀ (fun y => U.flow (b y) (F y)) z ∧
    ∀ w : A, mfderiv R I₀ (fun y => U.flow (b y) (F y)) z w =
      fderiv ℝ b z w • D.gradient u (U.flow (b z) (F z)) +
        mfderiv I₀ I₀ (U.flow (b z)) (F z) (mfderiv R I₀ F z w) := by
  have hd := U.smooth.mdifferentiable (by simp) (b z, F z)
  have h := hb.mdifferentiableAt.prodMk hF
  refine ⟨hd.comp z h, ?_⟩
  intro w
  have he := mfderiv_comp z hd h
  rw [mfderiv_prodMk hb.mdifferentiableAt hF] at he
  have he' := congrArg (fun L => L w) he
  change mfderiv R I₀ (fun y => U.flow (b y) (F y)) z w =
    mfderiv (𝓘(ℝ, ℝ).prod I₀) I₀ (fun p : ℝ × X => U.flow p.1 p.2) (b z, F z)
      (mfderiv R 𝓘(ℝ, ℝ) b z w, mfderiv R I₀ F z w) at he'
  have ht := (U.curve (F z) (b z)).mfderiv
  change mfderiv 𝓘(ℝ, ℝ) I₀ (fun s => U.flow s (F z)) (b z) =
    (1 : ℝ →L[ℝ] ℝ).smulRight (D.gradient u (U.flow (b z) (F z))) at ht
  rw [he', mfderiv_prod_eq_add_apply hd, mfderiv_eq_fderiv]
  change mfderiv 𝓘(ℝ, ℝ) I₀ (fun s => U.flow s (F z)) (b z) (fderiv ℝ b z w) + _ = _
  rw [ht]
  rfl

/-- The complex line acts by successive real and imaginary translations. -/
def action (x : X) (z : ℂ) := V.flow z.im (U.flow z.re x)

/-- The parameter and the starting point may vary simultaneously.
Only forward atlas compatibility is used here. -/
theorem holomorphic_varying (ha : K.AtlasCompatible d)
    (hJ : ∀ x, D.gradient v x = K.J x (D.gradient u x))
    {F : A → X} {b : A → ℂ} {z : A}
    (hF : MDifferentiableAt R I₀ F z)
    (hL : ∀ w : A, mfderiv R I₀ F z (Complex.I • w) =
      K.J (F z) (mfderiv R I₀ F z w))
    (hb : DifferentiableAt ℂ b z) :
    MDifferentiableAt 𝓘(ℂ, A) I₁ (fun y => U.action V (F y) (b y)) z := by
  have hr := Complex.reCLM.hasFDerivAt.comp z (hb.hasFDerivAt.restrictScalars ℝ)
  have hi := Complex.imCLM.hasFDerivAt.comp z (hb.hasFDerivAt.restrictScalars ℝ)
  obtain ⟨h₁, h₁'⟩ := U.varying_slice hF hr.differentiableAt
  obtain ⟨h₂, h₂'⟩ := V.varying_slice h₁ hi.differentiableAt
  apply holomorphic_parametrization K ha h₂
  intro w
  let x := F z
  let y := U.flow (b z).re x
  let a := V.flow (b z).im y
  let L := mfderiv I₀ I₀ (U.flow (b z).re) x
  let M := mfderiv I₀ I₀ (V.flow (b z).im) y
  have hder (r : A) :
      mfderiv R I₀ (fun p => U.action V (F p) (b p)) z r =
        (fderiv ℂ b z r).im • D.gradient v a +
        ((fderiv ℂ b z r).re • D.gradient u a + M (L (mfderiv R I₀ F z r))) := by
    have he := h₂' r
    rw [h₁', map_add, map_smul, V.preserves_gradient U.potential U.parallel,
      hr.fderiv, hi.fderiv] at he
    exact he
  change mfderiv R I₀ (fun p => U.action V (F p) (b p)) z (Complex.I • w) =
    K.J a (mfderiv R I₀ (fun p => U.action V (F p) (b p)) z w)
  have hU (r) : L (K.J x r) = K.J y (L r) := U.preserves_complex_structure K _ _ _
  have hV (r) : M (K.J y r) = K.J a (M r) := V.preserves_complex_structure K _ _ _
  rw [hder, hder, map_smul, smul_eq_mul, Complex.I_mul_im, Complex.I_mul_re,
    hL, hU, hV, hJ a, map_add, map_add, map_smul, map_smul, K.sq, smul_neg, neg_smul,
    add_left_comm]

/-- Every orbit is a holomorphic map from the complex line. -/
theorem holomorphic_orbit (ha : K.AtlasCompatible d)
    (hJ : ∀ x, D.gradient v x = K.J x (D.gradient u x)) (x : X) :
    MDifferentiable 𝓘(ℂ, ℂ) I₁ (U.action V x) := by
  intro z
  refine U.holomorphic_varying V K ha hJ (F := fun _ : ℂ => x)
    (b := id) mdifferentiableAt_const ?_ differentiableAt_id
  intro w
  rw [mfderiv_const]
  simp


/-- The flows of two parallel gradients commute. -/
theorem commute (s t : ℝ) (x : X) :
    V.flow s (U.flow t x) = U.flow t (V.flow s x) := by
  have hγ : IsMIntegralCurve (fun r => V.flow s (U.flow r x)) (D.gradient u) := by
    intro r
    have hd := ((V.smooth_slice s).mdifferentiable (by simp)
      (U.flow r x)).hasMFDerivAt.comp r (U.curve x r)
    have he : (mfderiv I₀ I₀ (V.flow s) (U.flow r x)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (D.gradient u (U.flow r x))) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (D.gradient u (V.flow s (U.flow r x))) := by
      apply ContinuousLinearMap.ext
      intro w
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.smulRight_apply, map_smul,
        V.preserves_gradient U.potential U.parallel]
    rw [he] at hd
    exact hd
  have hv : ContMDiff I₀ (I₀).tangent 1
      (fun y => (⟨y, D.gradient u y⟩ : TangentBundle I₀ X)) :=
    fun y => (D.contMDiffAt_gradient (U.potential y)).of_le (by simp)
  have eq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless hv hγ (U.curve (V.flow s x))
    (t₀ := 0) (by simp [U.zero])
  exact congrFun eq t

theorem action_add (x : X) (z w : ℂ) :
    U.action V (U.action V x z) w = U.action V x (w + z) := by
  unfold action
  rw [← U.commute V, ← V.add, ← U.add, Complex.add_re, Complex.add_im]

theorem action_zero (x : X) : U.action V x 0 = x := by
  simp only [action, Complex.zero_im, Complex.zero_re, U.zero, V.zero]

/-- Joint holomorphicity in the initial point and the complex parameter. -/
theorem holomorphic_action [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X]
    (ha : K.AtlasCompatible d) (hi : RealInverseCharts n d X)
    (hJ : ∀ x, D.gradient v x = K.J x (D.gradient u x)) :
    MDifferentiable ((I₁).prod 𝓘(ℂ, ℂ)) I₁ (fun p : X × ℂ => U.action V p.1 p.2) := by
  rintro ⟨x, z⟩
  let c := chartAt (Fin d → ℂ) x
  let p := (c x, z)
  have hd : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) I₀ c.symm (c x) := hi x
  have hf : DifferentiableAt ℝ (@Prod.fst (Fin d → ℂ) ℂ) p := differentiableAt_fst
  apply (mdifferentiableAt_iff_source_of_mem_source (mem_chart_source _ (x,z))).mpr
  apply MDifferentiableAt.mdifferentiableWithinAt
  apply U.holomorphic_varying V K ha hJ (hd.comp p hf.mdifferentiableAt)
    (b := Prod.snd) _ differentiableAt_snd
  intro w
  rw [mfderiv_comp p hd hf.mdifferentiableAt, mfderiv_eq_fderiv, fderiv_fst]
  exact inverse_chart_linear K ha hi x w.1

end KahlerRigidity.ParallelTranslation
