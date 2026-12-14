/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0 as described in the file LICENSE.
Adapted from PoincareConjecture commit 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/Comparison/{Toponogov/IndexComparison,
Toponogov/RadialHessian,Hessian/Radial}. Here we estimate a pair of Jacobi
fields whose terminal values span a complex line.
-/
import KahlerRigidity.CheegerColding.ComplexSupportJacobi
import KahlerRigidity.LiuDistance

/-! # Hessian comparison along arbitrary complex lines in exponential coordinates -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Bundle RealInnerProductSpace

namespace PoincareMT.RiemannianMetric.Hessian

open ConnectionVariation ConnectionAlongCurve CoordinateExponential
open Toponogov

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

open KahlerRigidity.Liu

set_option maxHeartbeats 1200000 in
/-- Trace the radial second variation in a pair of terminal directions
related by the complex structure. -/
theorem radial_pairing_add_le_of_bisectional [T2Space M]
    (g : RiemannianMetric n M) (D : LeviCivitaData g)
    (K : ParallelComplexStructure D) (hbis : K.NonnegativeBisectional)
    {e : EuclideanSpace ℝ (Fin n) → M} {R : ℝ}
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hnorm : ∀ a b, g.pullbackCoefficients e 0 a b = inner ℝ a b)
    (hradial : ∀ v ∈ Metric.ball 0 R,
      g.IsGeodesicOn (fun r : ℝ => e (r • v))
        {r : ℝ | r • v ∈ Metric.ball 0 R})
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R) (hv0 : v ≠ 0)
    (hi : Function.Bijective (mfderiv (𝓡 n) (𝓡 n) e v))
    (hmin : g.edist (e 0) (e v) = ENNReal.ofReal ‖v‖)
    (w w' : EuclideanSpace ℝ (Fin n))
    (hw : mfderiv (𝓡 n) (𝓡 n) e v w' = K.J (e v) (mfderiv (𝓡 n) (𝓡 n) e v w)) :
    g.pullbackCoefficients e v
        (w + coordinateChristoffel (g.pullbackCoefficients e) v v w) w +
      g.pullbackCoefficients e v
        (w' + coordinateChristoffel (g.pullbackCoefficients e) v v w') w' ≤
      g.pullbackCoefficients e v w w + g.pullbackCoefficients e v w' w' := by
  obtain ⟨S, a, _, h0, ha, _, hdom⟩ := exists_radial_variation_rectangle hv w
  let q : ℝ → M := fun r => e (r • v)
  let J (w : EuclideanSpace ℝ (Fin n)) : (r : ℝ) → TangentSpace (𝓡 n) (q r) := fun r =>
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (r • (v + s • w))) 0 1
  have htime (r : ℝ) (hr : r ∈ Ioo (-a) a) : r • v ∈ Metric.ball 0 R := by
    simpa only [zero_smul, add_zero] using hdom 0 h0 r hr
  have hqgeo : g.IsGeodesicOn q (Ioo (-a) a) :=
    fun r hr => hradial v hv r (htime r hr)
  have hzero : (0 : ℝ) ∈ Ioo (-a) a := by constructor <;> linarith
  have hspeed0 :
      g.tangentNorm (q 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 0 1) = ‖v‖ := by
    have hvel := radial_velocity_eq_differential v
      ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds (htime 0 hzero))).mdifferentiableAt
        (by simp))
    change g.tangentNorm (e ((0 : ℝ) • v))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 0 1) = ‖v‖
    rw [hvel]
    change Real.sqrt (g.pullbackCoefficients e ((0 : ℝ) • v) v v) = ‖v‖
    rw [zero_smul, hnorm, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]
  have hspeed : ∀ r ∈ Icc (0 : ℝ) 1,
      g.tangentNorm (q r) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q r 1) = ‖v‖ := by
    intro r hr
    have ht : r ∈ Ioo (-a) a := by constructor <;> linarith [hr.1, hr.2]
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-a) a).isPreconnected
      (fun s hs => (hqgeo.hasDerivAt_tangentNorm_zero hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hqgeo.hasDerivAt_tangentNorm_zero hs).deriv) ht hzero
    exact hconst.trans hspeed0
  have hJac (w : EuclideanSpace ℝ (Fin n)) :
      Conjugate.BasedJacobi D q (Ioo (-a) a) (J w) := by
    refine ⟨?_, ?_, radialVariation_field_zero e v w⟩
    · exact fun r hr => contDiffAt_chartField_radialVariation_of_ball he v w (htime r hr)
    · intro r hr
      exact eq_neg_of_add_eq_zero_left (g.radialVariation_jacobi D he hradial hv w hr)
  have hsub : Icc (-a / 2) ((a + 1) / 2) ⊆ Ioo (-a) a := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hfield (w : EuclideanSpace ℝ (Fin n)) : J w 1 = mfderiv (𝓡 n) (𝓡 n) e v w :=
    radialVariation_field_one v w
      ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds hv)).mdifferentiableAt (by simp))
  have hcomplex : J w' 1 = K.J (q 1) (J w 1) := by
    have heq := congrArg (fun z : EuclideanSpace ℝ (Fin n) =>
      (show EuclideanSpace ℝ (Fin n) from K.J (e z) (mfderiv (𝓡 n) (𝓡 n) e v w)))
      (one_smul ℝ v)
    rw [hfield, hfield, hw]
    exact heq.symm
  have hbound := Conjugate.jacobi_inner_add_le_of_bisectional D K hbis
    (by linarith : -a / 2 < 0) (by linarith : 1 < (a + 1) / 2)
    isOpen_Ioo hqgeo hsub (hJac w) (hJac w') hcomplex (norm_pos_iff.mpr hv0) hspeed
    (by simpa only [q, zero_smul, one_smul] using hmin)
  rw [radialVariation_endpoint_pairing_eq g he hv hi w,
    radialVariation_endpoint_pairing_eq g he hv hi w', hfield, hfield] at hbound
  have hpair (w : EuclideanSpace ℝ (Fin n)) := congrArg
    (fun z : EuclideanSpace ℝ (Fin n) => g.inner (e z)
      (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) e v w)
      (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) e v w))
      (one_smul ℝ v)
  exact hbound.trans_eq (congrArg₂ (· + ·) (hpair w) (hpair w'))

end PoincareMT.RiemannianMetric.Hessian

