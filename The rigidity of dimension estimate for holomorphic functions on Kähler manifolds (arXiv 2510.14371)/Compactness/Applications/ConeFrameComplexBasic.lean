import Applications.ConeFrameOrthogonal
import KahlerRigidity.ContactFields

/-!
# Approximate complex coordinates from an affine frame

The imaginary part is the pairing of the radial field with the
rotation of the coordinate gradient. Its differential contains two
Hessian terms. Parallelism of the complex structure cancels the
identity part of the radial Hessian in the Cauchy–Riemann error.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle ENNReal InnerProductSpace

namespace CheegerColding.ConePotential

open KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m k : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {q x : X} {R δ ε s a c : ℝ} {u : X → ℝ} {b : Fin k → X → ℝ}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))
local notation "E" => EuclideanSpace ℝ (Fin (m+1))



open UniformWeight GradientEstimate
open private sum_energy from Applications.ConePotentialDbar

def frameCoordinate (q : X) (u f : X → ℝ) (x : X) : ℂ :=
  ⟨f x - f q,g.inner x (K.J x (D.gradient f x)) (D.gradient u x)⟩

variable {f : X → ℝ}

omit [MeasurableSpace X] [BorelSpace X] in
theorem frameCoordinate_smooth (q : X) (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u)
    (hf : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ f) :
    ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ (fun x => (frameCoordinate K q u f x).re) ∧
    ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ (fun x => (frameCoordinate K q u f x).im) :=
  ⟨hf.sub contMDiff_const,fun x =>
    (inner_reg g (K.rotate_reg (gradient_reg D (Eventually.of_forall hf)))
      (gradient_reg D (Eventually.of_forall hu)) (x := x)).self_of_nhds⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem frameCoordinate_gradient (q : X) (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u)
    (hf : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ f) (x : X) :
    D.gradient (fun y => (frameCoordinate K q u f y).im) x =
      D.connection (D.gradient u) x (K.J x (D.gradient f x)) -
      D.connection (D.gradient f) x (K.J x (D.gradient u x)) := by
  apply (g.inner_isInvertible x).injective
  ext v
  have hV := gradient_reg D (x := x) (Eventually.of_forall hf)
  have hW := gradient_reg D (x := x) (Eventually.of_forall hu)
  have h := inner_derivative D (K.rotate_reg hV) hW v
  have he : D.connection (K.rotate (D.gradient f)) x v =
      K.J x (D.connection (D.gradient f) x v) := K.parallel _ _ hV.self_of_nhds v
  rw [he,K.skew,g.symm x (K.rotate (D.gradient f) x)] at h
  rw [D.inner_gradient,map_sub,sub_apply,
    ← D.hessian_eq_inner_connection_gradient (hu x),
    ← D.hessian_eq_inner_connection_gradient (hf x),
    D.hessian_symm hu x _ v,D.hessian_symm hf x _ v,
    D.hessian_eq_inner_connection_gradient (hu x),
    D.hessian_eq_inner_connection_gradient (hf x),sub_eq_neg_add]
  exact h

omit [MeasurableSpace X] [BorelSpace X] in
theorem frameCoordinate_dbar (q : X) (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u)
    (hf : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ f) (x : X) :
    dbar K (fun y => (frameCoordinate K q u f y).re)
      (fun y => (frameCoordinate K q u f y).im) x =
      K.J x ((D.connection (D.gradient u) x (K.J x (D.gradient f x)) - K.J x (D.gradient f x)) +
        -D.connection (D.gradient f) x (K.J x (D.gradient u x))) := by
  have hz : D.gradient (fun _ => f q) x = 0 := by
    apply (g.inner_isInvertible x).injective
    ext z
    rw [D.inner_gradient,mvfderiv_const,map_zero]
  rw [dbar,frameCoordinate_gradient K q hu hf]
  change D.gradient (fun y => f y - f q) x + _ = _
  rw [gradient_subtract D hf contMDiff_const,hz,sub_zero,map_add,map_sub,map_sub,K.sq,map_neg]
  abel

omit [MeasurableSpace X] [BorelSpace X] in
theorem frameCoordinate_dbar_bound (q : X) (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u)
    (hf : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ f) (x : X) :
    let W := dbar K (fun y => (frameCoordinate K q u f y).re)
      (fun y => (frameCoordinate K q u f y).im)
    g.inner x (W x) (W x) ≤
      2*energy D f x*hessianError D u x + 2*energy D u x*hessianSq D f x := by
  dsimp only
  rw [frameCoordinate_dbar K q hu hf,K.isometry]
  let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) := ⟨g.toRiemannianMetric⟩
  let V := D.connection (D.gradient u) x (K.J x (D.gradient f x)) - K.J x (D.gradient f x)
  let W := D.connection (D.gradient f) x (K.J x (D.gradient u x))
  have h := sum_energy V (-W)
  rw [inner_neg_left,inner_neg_right,neg_neg] at h
  have hv : g.inner x V V ≤ energy D f x * hessianError D u x := by
    have h₁ := hessian_error_apply D u x (K.J x (D.gradient f x))
    dsimp only at h₁
    rw [K.isometry] at h₁
    exact h₁
  have hw : g.inner x W W ≤ energy D u x * hessianSq D f x := by
    have h₁ := hessianSq_apply D hf x (K.J x (D.gradient u x))
    rw [K.isometry] at h₁
    exact h₁
  rw [mul_assoc,mul_assoc 2]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num))
    (mul_le_mul_of_nonneg_left hw (by norm_num)))

end CheegerColding.ConePotential
