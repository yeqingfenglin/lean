import KahlerRigidity.LiuApplications
import KahlerRigidity.CheegerColding.LinearGradientSlope
import PoincareLib.Geometry.Riemannian.ScalarOperators.Gradient.Lipschitz
import PoincareLib.Geometry.Riemannian.Metric.Gradient
import PoincareLib.Geometry.Riemannian.Measure.HausdorffDensity.LocalDistance

/-!
# The gradient length of a linear growth holomorphic function

Complex linearity identifies the metric slope of a holomorphic function
with the length of the gradient of its real part. The three-circle theorem
turns each pointwise slope into a Lipschitz bound at every other point.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Filter Manifold
open scoped Manifold ContDiff Bundle ENNReal NNReal Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

section Slope

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {f : X → ℂ}

private theorem rotated_norm (x : X) (v : TangentSpace (𝓡 m) x) (a : ℂ) :
    g.tangentNorm x (a.re • v - a.im • K.J x v) = ‖a‖ * g.tangentNorm x v := by
  have he : g.inner x (a.re • v - a.im • K.J x v) (a.re • v - a.im • K.J x v) =
      ‖a‖^2 * g.inner x v v := by
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, K.isometry,
      K.skew x v v, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  unfold RiemannianMetric.tangentNorm
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- A complex-linear differential has no loss in passing from its real
part to its complex norm. Rotate the input so that the output is real. -/
private theorem complex_differential_le
    (hf : ContMDiff (𝓡 m) 𝓘(ℝ, ℂ) ∞ f)
    (hlin : ∀ x v, mvfderiv (𝓡 m) f x (K.J x v) = Complex.I * mvfderiv (𝓡 m) f x v)
    (x : X) (v : TangentSpace (𝓡 m) x) :
    ‖mvfderiv (𝓡 m) f x v‖ ≤
      g.tangentNorm x (D.gradient (fun y => (f y).re) x) * g.tangentNorm x v := by
  let u := fun z => (f z).re
  let a := mvfderiv (𝓡 m) f x v
  have hre (w : TangentSpace (𝓡 m) x) :
      mvfderiv (𝓡 m) u x w = (mvfderiv (𝓡 m) f x w).re := by
    change mvfderiv (𝓡 m) (Complex.reCLM ∘ f) x w = _
    rw [mvfderiv_comp x Complex.reCLM.differentiableAt.mdifferentiableAt
      ((hf x).mdifferentiableAt (by simp))]
    simp only [ContinuousLinearMap.comp_apply, mvfderiv, mfderiv_eq_fderiv,
      ContinuousLinearMap.fderiv]
    rfl
  change ‖a‖ ≤ g.tangentNorm x (D.gradient u x) * g.tangentNorm x v
  rcases (norm_nonneg a).eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have he : mvfderiv (𝓡 m) u x (a.re • v - a.im • K.J x v) = ‖a‖^2 := by
    rw [map_sub, map_smul, map_smul, hre, hre, hlin, smul_eq_mul, smul_eq_mul,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [a]
  have hb := D.abs_mvfderiv_le_gradient_norm u x (a.re • v - a.im • K.J x v)
  rw [he, abs_of_nonneg (sq_nonneg _), K.rotated_norm, pow_two, mul_left_comm
    (g.tangentNorm x (D.gradient u x))] at hb
  exact le_of_mul_le_mul_left hb h

variable [ConnectedSpace X]

private theorem local_slope
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hf : ContMDiff (𝓡 m) 𝓘(ℝ, ℂ) ∞ f)
    (hlin : ∀ x v, mvfderiv (𝓡 m) f x (K.J x v) = Complex.I * mvfderiv (𝓡 m) f x v)
    (x : X) {C : ℝ} (hC : g.tangentNorm x (D.gradient (fun y => (f y).re) x) < C) :
    ∀ᶠ z in 𝓝 x, dist (f z) (f x) ≤ C * dist x z := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 m) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓡 m) : X → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let u := fun y => (f y).re
  have hpos : 0 < C := (Real.sqrt_nonneg _).trans_lt hC
  let c : ℝ≥0 := ⟨C, hpos.le⟩
  let s := {z : X | g.tangentNorm z (D.gradient u z) < C}
  have hcont : Continuous (fun z => g.tangentNorm z (D.gradient u z)) :=
    g.continuous_tangentNorm_gradient (smooth_parts hf).1
  have hs : s ∈ 𝓝 x := (isOpen_lt hcont continuous_const).mem_nhds hC
  have hbound (z : X) (hz : z ∈ s) : ‖mfderiv (𝓡 m) 𝓘(ℝ, ℂ) f z‖ₑ ≤ c := by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    apply ContinuousLinearMap.opNorm_le_bound _ hpos.le
    intro v
    change ‖mvfderiv (𝓡 m) f z v‖ ≤ C * g.tangentNorm z v
    exact (K.complex_differential_le hf hlin z v).trans
      (mul_le_mul_of_nonneg_right hz.le (Real.sqrt_nonneg _))
  obtain ⟨V, hV, _, hlip⟩ :=
    Poincare.exists_nhds_edist_le_mul_riemannianEDist_of_mfderiv_le
      (I := 𝓡 m) hs (fun z _ => (hf z).of_le (by simp)) (show 0 < c from hpos) hbound
  filter_upwards [hV] with z hz
  have he := hlip x (mem_of_mem_nhds hV) z hz
  change edist (f x) (f z) ≤ (c : ℝ≥0∞) * g.edist x z at he
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (g.edist_ne_top x z)) he
  rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_mul, ENNReal.coe_toReal] at h
  rw [dist_comm (f z), hd]
  exact h

end Slope

variable {m n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X] [NoncompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

/-- For every holomorphic function of at most linear growth the squared
gradient length of the real part is constant. -/
theorem linear_gradient_constant (ha : K.AtlasCompatible n) (hm : 0 < m)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) {p : X} {f : X → ℂ} (hf : f ∈ O n p 1) (x y : X) :
    g.inner x (D.gradient (fun z => (f z).re) x) (D.gradient (fun z => (f z).re) x) =
    g.inner y (D.gradient (fun z => (f z).re) y) (D.gradient (fun z => (f z).re) y) := by
  let u := fun z => (f z).re
  let L := fun z => g.tangentNorm z (D.gradient u z)
  obtain ⟨hs, hl⟩ := K.smooth_and_linear ha hf.1
  have hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ u := (smooth_parts hs).1
  have hlocal (z : X) : ∃ C : ℝ, ∀ᶠ w in 𝓝 z, dist (f w) (f z) ≤ C * dist z w :=
    ⟨L z + 1, K.local_slope hd hs hl z (lt_add_one _)⟩
  have ht := (K.estimates ha hm hc hd hb).1
  have hle (a b : X) : L a ≤ L b := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro C hC
    have hpos : 0 < C := (Real.sqrt_nonneg _).trans_lt hC
    have hglob := global_linear_slope ht hf hlocal hpos (K.local_slope hd hs hl b hC)
    apply D.gradient_norm_le_of_distance_lipschitz (f := u) hpos.le _ ((hu a).mdifferentiableAt (by simp))
    intro z w
    have h := hglob w z
    rw [dist_eq_norm, dist_comm w, hd] at h
    exact (Complex.abs_re_le_norm (f z - f w)).trans h
  have he : L x = L y := le_antisymm (hle x y) (hle y x)
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change inner ℝ (D.gradient u x) (D.gradient u x) = inner ℝ (D.gradient u y) (D.gradient u y)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  exact congrArg (· ^ 2) he

end KahlerRigidity.Liu.ParallelComplexStructure
