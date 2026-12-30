import Applications.ConePotentialUniform
import CheegerColding.ScaledVolume
import PoincareLib.Geometry.Riemannian.Comparison.Hessian.Locality
import PoincareLib.Geometry.Riemannian.ScalarOperators.Divergence

/-!
# Returning a quadratic approximation to the original metric

The adjusted potential has the negative of the normalized gradient. Its
Hessian error is measured as the Hilbert–Schmidt norm of the covariant
derivative of the gradient minus the identity. This expression has
scaling degree zero, independently of the orthonormal basis used.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

open Set Filter Metric MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle ENNReal NNReal

namespace CheegerColding.ConePotential

open GradientEstimate

variable {m : ℕ} {X : Type*} [MetricSpace X]

section Geometry

variable [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X]
  [IsManifold (𝓡 (m+1)) ∞ X] {g : RiemannianMetric (m+1) X}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "TX" => TangentSpace (𝓡 (m+1))

/-- Squared norm of the Hessian minus the metric. -/
def hessianError (D : LeviCivitaData g) (u : X → ℝ) (x : X) : ℝ :=
  let b := g.orthonormalBasis x
  let A := D.connection (D.gradient u) x
  ∑ i, g.inner x (A (b i) - b i) (A (b i) - b i)

theorem hessianError_nonneg (D : LeviCivitaData g) (u : X → ℝ) (x : X) :
    0 ≤ hessianError D u x := by
  let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hn (v : TX x) : 0 ≤ g.inner x v v := real_inner_self_nonneg (x:=v)
  exact Finset.sum_nonneg fun _ _ => hn _

def restore (r : ℝ) (F : X → ℝ) (y : X) : ℝ :=
  r^2*(64^2/2) + (-(r^2)) * F y

variable (D : LeviCivitaData g) {F : X → ℝ} {r : ℝ} (hr : 0 < r)

omit [IsManifold (𝓡 (m+1)) ∞ X] in
theorem restore_smooth (r : ℝ) (hF : ContMDiff Iᵣ 𝓘(ℝ, ℝ) ∞ F) :
    ContMDiff Iᵣ 𝓘(ℝ, ℝ) ∞ (restore r F) :=
  contMDiff_const.add (contMDiff_const.mul hF)

private theorem inner_neg (G : RiemannianMetric (m+1) X) (x : X) (u v : TX x) :
    G.inner x (-u) v = -G.inner x u v := by
  rw [G.symm x (-u) v,map_neg (G.inner x v),G.symm x v u]

theorem restore_gradient (hF : ContMDiff Iᵣ 𝓘(ℝ, ℝ) ∞ F) (x : X) :
    D.gradient (restore r F) x =
      -(rescaledMetric_connection g D (r⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2)).gradient F x := by
  let hc := pow_pos (inv_pos.mpr hr) 2
  let G := rescaledMetric g (r⁻¹ ^ 2) hc
  let D' := rescaledMetric_connection g D (r⁻¹ ^ 2) hc
  apply (G.inner_isInvertible x).injective
  ext v
  change G.inner x (D.gradient (restore r F) x) v = G.inner x (-(D'.gradient F x)) v
  rw [inner_neg,D'.inner_gradient]
  have hf : ContMDiffAt Iᵣ 𝓘(ℝ, ℝ) ∞ (fun y => (-(r^2)) * F y) x :=
    contMDiffAt_const.mul (hF x)
  unfold G restore
  rw [rescaledMetric_inner,D.inner_gradient,
    mvfderiv_fun_add mdifferentiableAt_const
      (hf.mdifferentiableAt (by simp)),
    add_apply,mvfderiv_const,zero_apply,zero_add,mvfderiv_const_mul]
  field_simp

theorem restore_connection (hF : ContMDiff Iᵣ 𝓘(ℝ, ℝ) ∞ F) (x : X) :
    let D' := rescaledMetric_connection g D (r⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2)
    D.connection (D.gradient (restore r F)) x = -D'.connection (D'.gradient F) x := by
  intro D'
  let G := rescaledMetric g (r⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2)
  ext v
  apply (G.inner_isInvertible x).injective
  ext w
  change G.inner x (D.connection (D.gradient (restore r F)) x v) w =
    G.inner x (-(D'.connection (D'.gradient F) x v)) w
  rw [inner_neg,← D'.hessian_eq_inner_connection_gradient (hF x)]
  unfold G
  rw [rescaledMetric_inner,← D.hessian_eq_inner_connection_gradient (restore_smooth r hF x)]
  change (r⁻¹ ^ 2) * D.hessian (restore r F) x v w = -D.hessian F x v w
  have hf : ContMDiffAt Iᵣ 𝓘(ℝ, ℝ) ∞ (fun y => (-(r^2)) * F y) x :=
    contMDiffAt_const.mul (hF x)
  unfold restore
  rw [D.hessian_const_add_at hf,D.hessian_const_mul]
  field_simp

theorem restore_laplacian (hF : ContMDiff Iᵣ 𝓘(ℝ, ℝ) ∞ F) (x : X) :
    D.laplacian (restore r F) x =
      -(rescaledMetric_connection g D (r⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2)).laplacian F x := by
  let D' := rescaledMetric_connection g D (r⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2)
  rw [D.laplacian_eq_trace_connection_gradient (restore_smooth r hF x),
    D'.laplacian_eq_trace_connection_gradient (hF x),restore_connection D hr hF x]
  exact map_neg _ _

theorem restore_gradient_norm (hF : ContMDiff Iᵣ 𝓘(ℝ, ℝ) ∞ F) (x : X) :
    let hc := pow_pos (inv_pos.mpr hr) 2
    let G := rescaledMetric g (r⁻¹ ^ 2) hc
    let D' := rescaledMetric_connection g D (r⁻¹ ^ 2) hc
    g.tangentNorm x (D.gradient (restore r F) x) =
      r * G.tangentNorm x (D'.gradient F x) := by
  intro hc G D'
  rw [restore_gradient D hr hF]
  unfold RiemannianMetric.tangentNorm G
  rw [rescaledMetric_inner,inner_neg,map_neg (g.inner x _),neg_neg,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_pos.mpr hr).le,← mul_assoc,
    mul_inv_cancel₀ hr.ne',one_mul]

theorem restore_hessian (hF : ContMDiff Iᵣ 𝓘(ℝ, ℝ) ∞ F) (x : X) :
    hessianError D (restore r F) x =
      coneHessianSq (rescaledMetric_connection g D (r⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2)) F x := by
  let hc := pow_pos (inv_pos.mpr hr) 2
  let D' := rescaledMetric_connection g D (r⁻¹ ^ 2) hc
  let A := D'.connection (D'.gradient F) x
  let L : TX x →L[ℝ] TX x := A + ContinuousLinearMap.id ℝ _
  let B : TX x →ₗ[ℝ] TX x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun v w => g.inner x (L v) (L w))
      (fun _ _ _ => by simp only [map_add,add_apply])
      (fun _ _ _ => by simp only [map_smul,smul_apply,smul_eq_mul])
      (fun _ _ _ => by simp only [map_add])
      (fun _ _ _ => by simp only [map_smul,smul_eq_mul])
  have h (v : TX x) :
      g.inner x ((-A) v - v) ((-A) v - v) = B v v := by
    change g.inner x (-A v - v) (-A v - v) =
      g.inner x (A v + v) (A v + v)
    rw [show -A v - v = -(A v + v) by abel,inner_neg,map_neg (g.inner x _),neg_neg]
  have hscale := rescaledMetric_bilinear_trace g (r⁻¹ ^ 2) hc x B
  unfold hessianError coneHessianSq
  dsimp only
  rw [restore_connection D hr hF]
  let G := rescaledMetric g (r⁻¹ ^ 2) hc
  change (∑ i, g.inner x ((-A) (g.orthonormalBasis x i) - g.orthonormalBasis x i)
      ((-A) (g.orthonormalBasis x i) - g.orthonormalBasis x i)) =
    ∑ i, (r⁻¹ ^ 2) * B (G.orthonormalBasis x i) (G.orthonormalBasis x i)
  simp_rw [h]
  rw [← Finset.mul_sum]
  unfold G
  rw [hscale,← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]

end Geometry

end CheegerColding.ConePotential
