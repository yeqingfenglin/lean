/-
Copyright (c) 2026 The PoincareLib contributors.
Adapted from PoincareConjecture 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/Comparison/Hessian/{Inverse,Distance}.lean.
The paired comparison controls the Hessian along any complex line.
-/
import KahlerRigidity.CheegerColding.ComplexSupportRadial
import KahlerRigidity.CheegerColding.ComplexSupportPole

/-!
# Squared distance support under nonnegative holomorphic bisectional curvature

Shift the pole to the midpoint of a minimizing geodesic and take a
quadratic majorant of the squared sum of the two lengths. The resulting
smooth support has a uniform complex Hessian bound in all directions.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter PoincareMT
open scoped Manifold ContDiff Topology Bundle
namespace KahlerRigidity.Liu.ParallelComplexStructure

open PoincareMT.RiemannianMetric PoincareMT.CoordinateExponential
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {n : ℕ} {M : Type*} [MetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : LeviCivitaData g}

set_option maxHeartbeats 1200000 in
/-- The squared norm of an inverse radial branch has complex Hessian
bounded by four times the metric at a minimizing endpoint. -/
theorem squared_radius_pair (K : ParallelComplexStructure D) (hb : K.NonnegativeBisectional)
    {e : EuclideanSpace ℝ (Fin n) → M} {R : ℝ}
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hnorm : ∀ a b, g.pullbackCoefficients e 0 a b = inner ℝ a b)
    (hradial : ∀ v ∈ Metric.ball 0 R,
      g.IsGeodesicOn (fun r : ℝ => e (r • v))
        {r : ℝ | r • v ∈ Metric.ball 0 R})
    (B : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M)
    (heB : EqOn e B B.source)
    (hB : ContMDiffOn (𝓡 n) (𝓡 n) ∞ B B.source)
    (hBi : ContMDiffOn (𝓡 n) (𝓡 n) ∞ B.symm B.target)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R) (hvB : v ∈ B.source)
    (hv0 : v ≠ 0)
    (hmin : g.edist (e 0) (e v) = ENNReal.ofReal ‖v‖)
    (w : TangentSpace (𝓡 n) (e v)) :
    D.hessian (fun y => ‖B.symm y‖ ^ 2) (e v) w w +
      D.hessian (fun y => ‖B.symm y‖ ^ 2) (e v) (K.J (e v) w) (K.J (e v) w) ≤
      4 * g.inner (e v) w w := by
  have hD : B.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨hB.mdifferentiableOn (by simp), hBi.mdifferentiableOn (by simp)⟩
  have heq : e =ᶠ[𝓝 v] B :=
    Filter.eventuallyEq_of_mem (B.open_source.mem_nhds hvB) heB
  have hiB : (mfderiv (𝓡 n) (𝓡 n) B v).IsInvertible := ⟨hD.mfderiv hvB, rfl⟩
  have hi : (mfderiv (𝓡 n) (𝓡 n) e v).IsInvertible := by
    rw [heq.mfderiv_eq]
    exact hiB
  have hcoeff : g.pullbackCoefficients e =ᶠ[𝓝 v] g.pullbackCoefficients B := by
    filter_upwards [eventually_eventually_nhds.mpr heq] with y hy
    change e =ᶠ[𝓝 y] B at hy
    unfold pullbackCoefficients
    rw [hy.mfderiv_eq, hy.self_of_nhds]
  have hΓ : coordinateChristoffel (g.pullbackCoefficients e) v =
      coordinateChristoffel (g.pullbackCoefficients B) v := by
    funext a b
    simp only [coordinateChristoffel, hcoeff.self_of_nhds, hcoeff.fderiv_eq]
  have hgauss : ∀ᶠ y in 𝓝 v, ∀ z,
      g.pullbackCoefficients B y y z = inner ℝ y z := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hv, hcoeff] with y hy hcy z
    rw [← hcy]
    exact g.radial_gauss_identity D he hnorm hradial y hy z
  let z : TangentSpace (𝓡 n) (e v) → EuclideanSpace ℝ (Fin n) :=
    fun a => (mfderiv (𝓡 n) (𝓡 n) e v).inverse a
  have hbound := Hessian.radial_pairing_add_le_of_bisectional
    g D K hb he hnorm hradial hv hv0 hi.bijective hmin (z w) (z (K.J (e v) w))
    (by simp only [z, hi.self_apply_inverse])
  have hsq (a : TangentSpace (𝓡 n) (e v)) :
      D.hessian (fun y => ‖B.symm y‖ ^ 2) (e v) a a =
        2 * g.pullbackCoefficients B v
          (z a + coordinateChristoffel (g.pullbackCoefficients B) v v (z a)) (z a) := by
    have h := g.hessian_inverse_radius_sq D B hB hBi hvB hv0 hgauss (z a)
    rw [← heq.mfderiv_eq, ← heq.self_of_nhds, hi.self_apply_inverse] at h
    exact h
  rw [hcoeff.self_of_nhds, hΓ] at hbound
  have hquad (a : TangentSpace (𝓡 n) (e v)) :
      g.pullbackCoefficients B v (z a) (z a) = g.inner (e v) a a := by
    rw [← hcoeff.self_of_nhds]
    change g.inner (e v) (mfderiv (𝓡 n) (𝓡 n) e v (z a))
      (mfderiv (𝓡 n) (𝓡 n) e v (z a)) = _
    rw [hi.self_apply_inverse]
  rw [hquad w, hquad (K.J (e v) w), K.isometry] at hbound
  rw [hsq, hsq]
  linarith only [hbound]

set_option maxHeartbeats 1200000 in
/-- The squared distance to any pole admits a smooth upper support whose
real Hessian has uniformly bounded trace on each complex line. The same
support works simultaneously for every tangent vector at the contact point. -/
theorem squared_distance_support [ConnectedSpace M]
    (K : ParallelComplexStructure D) (hb : K.NonnegativeBisectional)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal) (p x : M) :
    ∃ (U : Set M) (F : M → ℝ), IsOpen U ∧ x ∈ U ∧
      ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ F U ∧ F x = dist p x ^ 2 ∧
      (∀ y ∈ U, dist p y ^ 2 ≤ F y) ∧
      ∀ v : TangentSpace (𝓡 n) x, D.hessian F x v v +
        D.hessian F x (K.J x v) (K.J x v) ≤ 8 * g.inner x v v := by
  by_cases hpx : p = x
  · subst p
    obtain ⟨U, F, hU, hx, hs, hF, hmaj, hh⟩ := squared_distance_support_pole D hc hd x
    refine ⟨U, F, hU, hx, hs, by simpa using hF, hmaj, ?_⟩
    intro v
    rw [hh, hh, K.isometry]
    by_cases hv : v = 0
    · simp [hv]
    linarith only [g.pos x v hv]
  obtain ⟨_, _, _, _, e, v, B, _, _, _, _, _, _, _, _, hn, he, _, _, hrad,
    hv, hv0, hx, hvnorm, _, _, hmin, _, hvB, _, heB, hB, hBi, _, hsm, hmajor⟩ :=
    g.exists_smooth_radial_inverse_branch_of_shift D hc p x hpx
      (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
  have hpair := squared_radius_pair K hb he hn (fun z hz => (hrad z hz).1)
    B heB hB hBi hv hvB hv0 hmin
  rw [hx] at hpair
  have hBv : B v = x := (heB hvB).symm.trans hx
  have hxB : x ∈ B.target := hBv ▸ B.map_source hvB
  let F := fun y => dist p x ^ 2 / 2 + 2 * ‖B.symm y‖ ^ 2
  have hs : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => 2 * ‖B.symm y‖ ^ 2) B.target :=
    contMDiffOn_const.mul (hsm.pow 2)
  refine ⟨B.target, F, B.open_target, hxB, contMDiffOn_const.add hs, ?_, ?_, ?_⟩
  · unfold F
    rw [show B.symm x = v by rw [← hBv, B.left_inv hvB], hvnorm, hd]
    ring
  · intro y hy
    have hle : dist p y ≤ (1 / 2) * dist p x + ‖B.symm y‖ := by
      rw [hd, hd]
      exact hmajor y hy
    refine (pow_le_pow_left₀ dist_nonneg hle 2).trans ?_
    unfold F
    nlinarith only [sq_nonneg (dist p x / 2 - ‖B.symm y‖)]
  have heq (w : TangentSpace (𝓡 n) x) :
      D.hessian F x w w = 2 * D.hessian (fun y => ‖B.symm y‖ ^ 2) x w w := by
    have hz : D.hessian (fun _ => (2 : ℝ)) x w w = 0 := by
      unfold LeviCivitaData.hessian LeviCivitaData.hessianOnFields
      simp [mvfderiv_const]
    unfold F
    rw [D.hessian_const_add_at (hs.contMDiffAt (B.open_target.mem_nhds hxB)),
      D.hessian_mul_at contMDiffAt_const
        ((hsm.contMDiffAt (B.open_target.mem_nhds hxB)).pow 2), hz, mvfderiv_const]
    simp
  intro w
  rw [heq, heq]
  linarith only [hpair w]

end KahlerRigidity.Liu.ParallelComplexStructure
