import KahlerRigidity.FlatCoveringRays

/-!
# The affine changes of exponential parameters of a flat Kähler metric

The lifted complex structure is parallel for a constant metric. Consequently
the changes of initial vector at two lifts of the same point are unitary.
The geodesic identity extends them to affine transformations preserving the
parametrization globally.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter PoincareMT PoincareMT.RiemannianMetric
open scoped Manifold ContDiff Topology Bundle ENNReal

namespace KahlerRigidity.Liu.ParallelComplexStructure

open private flat_local_isometry_branch constant_flat_structure from KahlerRigidity.FlatHolomorphic

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => EuclideanSpace ℂ (Fin n)
local notation "IR" => 𝓡 m

/-- Global exponential coordinates and their tangent maps at all points. -/
structure FlatParametrization (n : ℕ) [ChartedSpace (Fin n → ℂ) X]
    (hc : MetricComplete g) (p : X) where
  F : EuclideanSpace ℂ (Fin n) → X
  base : F 0 = p
  hol : MDifferentiable 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) 𝓘(ℂ, Fin n → ℂ) F
  localHomeo : IsLocalHomeomorph F
  smooth : MDifferentiable 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) IR F
  A : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) ≃L[ℝ] E
  deriv : ∀ x u, mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) IR F x u = A x u
  isom : ∀ x u w, g.inner (F x) (A x u) (A x w) = inner ℝ u w
  complex : ∀ x u, A x (Complex.I • u) = K.J (F x) (A x u)
  recenter : ∀ x u, F (x+u) = g.globalExponential hc (F x) (A x u)

/-- The flat Jacobi equation gives the parametrization based at any point. -/
theorem exists_flat_parametrization (ha : K.AtlasCompatible n) (hdim : m = 2*n)
    (hc : MetricComplete g)
    (hflat : ∀ p (u v w z : TangentSpace (𝓡 m) p), D.curvatureTensor p u v w z = 0)
    (p : X) : Nonempty (K.FlatParametrization n hc p) := by
  let e := g.globalExponential hc p
  have h := g.globalExponential_of_zero_curvature D hc hflat p
  have hmet : ∀ z u w : E, g.inner (e z) (mfderiv IR IR e z u)
      (mfderiv IR IR e z w) = g.inner p u w := fun z => (h z).2
  have he : IsLocalDiffeomorph IR IR ∞ e :=
    flat_local_isometry_branch (fun z => (h z).1) hmet
  let G := g.pullbackOfLocalDiffeomorph e he
  let J := K.pullback he G.leviCivitaData
  have hm (x u v : E) : G.inner x u v = g.inner p u v := hmet x u v
  have hcst (x u v : E) : G.inner x u v = G.inner 0 u v :=
    (hm x u v).trans (hm 0 u v).symm
  obtain ⟨L,hL,hJ⟩ := J.hermitian_frame hdim 0
  let F := e ∘ L
  let A : V → V ≃L[ℝ] E := fun z => L.trans (he.mfderivToContinuousLinearEquiv (by simp) (L z))
  have hLd : MDifferentiable 𝓘(ℝ, V) IR L :=
    mdifferentiable_iff_differentiable.mpr L.differentiable
  have hFd := (he.mdifferentiable (by simp)).comp hLd
  have hA (z v : V) : mfderiv 𝓘(ℝ, V) IR F z v = A z v := by
    rw [mfderiv_comp z (he.mdifferentiable (by simp) (L z)) (hLd z),
      mfderiv_eq_fderiv, L.fderiv]
    rfl
  have hC (z v : V) : A z (Complex.I • v) = K.J (F z) (A z v) := by
    change mfderiv IR IR e (L z) (L (Complex.I • v)) =
      K.J (e (L z)) (mfderiv IR IR e (L z) (L v))
    rw [hJ, ← constant_flat_structure J hcst (L v) (L z)]
    exact K.liftedJ_intertwines he (L z) (L v)
  refine ⟨F,?_,?_,he.isLocalHomeomorph.comp L.toHomeomorph.isLocalHomeomorph,
    hFd,A,hA,?_,hC,?_⟩
  · obtain ⟨_,_,h0,_,_,_,heq⟩ := g.exists_exponential_chart_eq_globalExponential_nhds hc p
    change g.globalExponential hc p (L 0) = p
    rw [map_zero, heq.self_of_nhds, h0]
  · intro z
    apply ParallelTranslation.holomorphic_parametrization K ha (hFd z)
    intro v
    rw [hA, hA, hC]
  · intro z u v
    exact (hcst (L z) (L u) (L v)).trans (hL u v)
  · intro z u
    change e (L (z + u)) = _
    rw [map_add]
    exact FlatCovering.recenter hc (e := e) (fun z => (h z).1) (p := p) hmet (L z) (L u)

namespace FlatParametrization

variable {K} {hc : MetricComplete g} {p : X} (P : K.FlatParametrization n hc p)

/-- A pair of distinct lifts determines a global fixed-point-free complex
affine deck transformation. -/
theorem affine_of_collision {a b : V} (hab : P.F a = P.F b) (hne : a ≠ b) :
    ∃ (B : V →ₗ[ℂ] V) (c : V), (∀ z, B z + c ≠ z) ∧ ∀ z, P.F (B z + c) = P.F z := by
  let T := (P.A a).trans (P.A b).symm
  have hT (u : V) : P.A b (T u) = P.A a u := (P.A b).apply_symm_apply _
  have hI (u : V) : T (Complex.I • u) = Complex.I • T u := by
    apply (P.A b).injective
    rw [hT, P.complex, P.complex, hT]
    exact congrArg (fun x : X => (show E from K.J x (P.A a u))) hab
  let B : V →ₗ[ℂ] V :=
    { toFun := T
      map_add' := map_add T
      map_smul' := by
        intro c u
        change T (c • u) = c • T u
        rw [← Complex.re_add_im c, add_smul, add_smul, mul_smul, mul_smul,
          Complex.coe_smul, Complex.coe_smul, Complex.coe_smul, Complex.coe_smul,
          map_add, map_smul, map_smul, hI] }
  let c := b - B a
  let τ := fun z => B z + c
  have hi (z : V) : P.F (τ z) = P.F z := by
    have ht : τ z = b + T (z - a) := by
      change B z + (b - B a) = b + B (z - a)
      rw [map_sub]
      abel
    rw [ht, P.recenter, hT]
    have h := P.recenter a (z - a)
    rw [add_sub_cancel] at h
    exact (congrArg (fun x : X => g.globalExponential hc x (P.A a (z-a))) hab.symm).trans h.symm
  refine ⟨B,c,?_,hi⟩
  intro z hz
  have hτ : Continuous τ := T.continuous.add continuous_const
  have he : τ = id := (T2Space.isSeparatedMap P.F).eq_of_comp_eq
    P.localHomeo.isLocallyInjective hτ continuous_id (funext hi) z hz
  apply hne
  have h := congrFun he a
  change B a + (b - B a) = a at h
  exact h.symm.trans (add_sub_cancel _ _)

end FlatParametrization

end KahlerRigidity.Liu.ParallelComplexStructure
