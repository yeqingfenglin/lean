import KahlerRigidity.UniformWeightBasic

/-!
# Weighted Laplacian formulas

The real and imaginary parts of the weighted scalar Laplacian have
the ordinary scalar Laplacian as their leading part. The weighted
Green formula is valid for an arbitrary smooth complex test against
the Laplacian of a compactly supported one.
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


private theorem divergence_rotated_gradient {b : X → ℝ} (hb : ContMDiff Iᵣ R ∞ b) (x : X) :
    divergence D (K.rotate (D.gradient b)) x = 0 := by
  let J := (K.J x).toLinearMap
  let B := (D.connection (D.gradient b) x).toLinearMap
  have he : (D.connection (K.rotate (D.gradient b)) x).toLinearMap = J * B :=
    LinearMap.ext fun v => K.parallel _ _ (D.contMDiff_gradient hb x) v
  have h : LinearMap.trace ℝ _ (J*B) = -LinearMap.trace ℝ _ (B*J) := by
    rw [trace_eq_sum g x,trace_eq_sum g x,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    let v := g.orthonormalBasis x i
    change g.inner x (K.J x (D.connection (D.gradient b) x v)) v =
      -g.inner x (D.connection (D.gradient b) x (K.J x v)) v
    rw [K.skew,← D.hessian_eq_inner_connection_gradient (hb x),
      ← D.hessian_eq_inner_connection_gradient (hb x),D.hessian_symm hb]
  rw [LinearMap.trace_mul_comm ℝ B J] at h
  rw [divergence,he]
  linarith

theorem divergence_dbar {a b : X → ℝ} (ha : ContMDiff Iᵣ R ∞ a)
    (hb : ContMDiff Iᵣ R ∞ b) (x : X) :
    divergence D (dbar K a b) x = D.laplacian a x := by
  have h := D.connection.isCovariantDerivativeOnUniv.add
    ((D.contMDiff_gradient ha x).mdifferentiableAt (by simp))
    ((rotate_smooth K (D.contMDiff_gradient hb) x).mdifferentiableAt (by simp))
  change divergence D (D.gradient a + K.rotate (D.gradient b)) x = _
  rw [divergence,h]
  change LinearMap.trace ℝ _ ((D.connection (D.gradient a) x).toLinearMap +
    (D.connection (K.rotate (D.gradient b)) x).toLinearMap) = _
  rw [map_add,
    ← D.laplacian_eq_trace_connection_gradient (ha x)]
  exact (congrArg (_ + ·) (divergence_rotated_gradient K hb x)).trans (add_zero _)

theorem gradient_const_mul (D : LeviCivitaData g) (t : ℝ) (a : X → ℝ) (x : X) :
    D.gradient (fun z => t * a z) x = t • D.gradient a x := by
  apply (g.inner_isInvertible x).injective
  ext v
  rw [D.inner_gradient,mvfderiv_const_mul,map_smul,smul_apply,smul_eq_mul,D.inner_gradient]

theorem rotate_dbar (a b : X → ℝ) :
    K.rotate (dbar K a b) = dbar K (fun z => (-1) * b z) a := by
  funext x
  simp only [rotate,dbar,map_add,K.sq,gradient_const_mul,neg_one_smul,add_comm]

theorem weightedLaplacian_re (φ : X → ℝ) {a b : X → ℝ}
    (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b) (x : X) :
    (weightedLaplacian K φ a b x).re =
      -D.laplacian a x + mvfderiv Iᵣ φ x (dbar K a b x) := by
  simp [weightedLaplacian,adjoint,divergence_dbar K ha hb]

theorem weightedLaplacian_im (φ : X → ℝ) {a b : X → ℝ}
    (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b) (x : X) :
    (weightedLaplacian K φ a b x).im =
      -D.laplacian b x - mvfderiv Iᵣ φ x (K.J x (dbar K a b x)) := by
  have hb' : ContMDiff Iᵣ R ∞ (fun z => (-1) * b z) := contMDiff_const.mul hb
  have hr : divergence D (fun z => K.J z (dbar K a b z)) x = -D.laplacian b x := by
    change divergence D (K.rotate (dbar K a b)) x = _
    rw [rotate_dbar,divergence_dbar K hb' ha,D.laplacian_const_mul,neg_one_mul]
  simp [weightedLaplacian,adjoint,hr]
  ring

theorem dbar_add {a b c d : X → ℝ} (ha : ContMDiff Iᵣ R ∞ a)
    (hb : ContMDiff Iᵣ R ∞ b) (hc : ContMDiff Iᵣ R ∞ c) (hd : ContMDiff Iᵣ R ∞ d)
    (x : X) : dbar K (fun z => a z + c z) (fun z => b z + d z) x =
      dbar K a b x + dbar K c d x := by
  unfold dbar
  rw [D.gradient_add ((ha x).mdifferentiableAt (by simp)) ((hc x).mdifferentiableAt (by simp)),
    D.gradient_add ((hb x).mdifferentiableAt (by simp)) ((hd x).mdifferentiableAt (by simp)),
    map_add]
  abel

theorem dbar_smul (t : ℝ) (a b : X → ℝ) (x : X) :
    dbar K (fun z => t * a z) (fun z => t * b z) x = t • dbar K a b x := by
  rw [dbar,gradient_const_mul,gradient_const_mul,map_smul,dbar,smul_add]

theorem weightedLaplacian_add (φ : X → ℝ) {a b c d : X → ℝ}
    (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b)
    (hc : ContMDiff Iᵣ R ∞ c) (hd : ContMDiff Iᵣ R ∞ d) :
    weightedLaplacian K φ (a+c) (b+d) =
      weightedLaplacian K φ a b + weightedLaplacian K φ c d := by
  have h₁ : ContMDiff Iᵣ R ∞ (fun z => a z+c z) := ha.add hc
  have h₂ : ContMDiff Iᵣ R ∞ (fun z => b z+d z) := hb.add hd
  funext x
  change weightedLaplacian K φ (fun z => a z+c z) (fun z => b z+d z) x =
    weightedLaplacian K φ a b x + weightedLaplacian K φ c d x
  apply Complex.ext
  · rw [Complex.add_re,weightedLaplacian_re K φ h₁ h₂,weightedLaplacian_re K φ ha hb,
      weightedLaplacian_re K φ hc hd,D.laplacian_add ha hc,dbar_add K ha hb hc hd,map_add]
    ring
  · rw [Complex.add_im,weightedLaplacian_im K φ h₁ h₂,weightedLaplacian_im K φ ha hb,
      weightedLaplacian_im K φ hc hd,D.laplacian_add hb hd,dbar_add K ha hb hc hd,
      map_add,map_add]
    ring

theorem weightedLaplacian_smul (φ : X → ℝ) {a b : X → ℝ}
    (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b) (t : ℝ) :
    weightedLaplacian K φ (t • a) (t • b) = t • weightedLaplacian K φ a b := by
  have h₁ : ContMDiff Iᵣ R ∞ (fun z => t*a z) := contMDiff_const.mul ha
  have h₂ : ContMDiff Iᵣ R ∞ (fun z => t*b z) := contMDiff_const.mul hb
  funext x
  change weightedLaplacian K φ (fun z => t*a z) (fun z => t*b z) x =
    t • weightedLaplacian K φ a b x
  apply Complex.ext
  · rw [Complex.smul_re,weightedLaplacian_re K φ h₁ h₂,weightedLaplacian_re K φ ha hb,
      D.laplacian_const_mul,dbar_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  · rw [Complex.smul_im,weightedLaplacian_im K φ h₁ h₂,weightedLaplacian_im K φ ha hb,
      D.laplacian_const_mul,dbar_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring

theorem weightedLaplacian_smooth {φ a b : X → ℝ} (hφ : ContMDiff Iᵣ R ∞ φ)
    (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b) :
    ContMDiff Iᵣ 𝓘(ℝ,ℂ) ∞ (weightedLaplacian K φ a b) := by
  have hV := dbar_smooth K ha hb
  have hc : ContMDiff R 𝓘(ℝ,ℂ) ∞ Complex.ofRealCLM := Complex.ofRealCLM.contDiff.contMDiff
  have hi : ContMDiff R 𝓘(ℝ,ℂ) ∞ (Complex.I • Complex.ofRealCLM) :=
    (Complex.I • Complex.ofRealCLM).contDiff.contMDiff
  exact (hc.comp (adjoint_smooth D hφ hV)).sub
    (hi.comp (adjoint_smooth D hφ (rotate_smooth K hV)))

theorem weightedLaplacian_support (φ : X → ℝ) {a b : X → ℝ}
    (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b)
    (ca : HasCompactSupport a) (cb : HasCompactSupport b) :
    HasCompactSupport (weightedLaplacian K φ a b) := by
  have hV := dbar_smooth K ha hb
  have hc := dbar_support K ca cb
  have h₁ := adjoint_support D φ hV hc
  have h₂ := adjoint_support D φ (rotate_smooth K hV) (rotate_support K hc)
  refine HasCompactSupport.of_support_subset_isCompact (h₁.isCompact.union h₂.isCompact)
    fun x hx => ?_
  by_contra hn
  obtain ⟨h,h'⟩ := not_or.mp hn
  have hz : adjoint D φ (fun y => K.J y (dbar K a b y)) x = 0 :=
    image_eq_zero_of_notMem_tsupport h'
  exact hx (by simp [weightedLaplacian,image_eq_zero_of_notMem_tsupport h,hz])

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
