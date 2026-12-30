import KahlerRigidity.FlatCurve
import KahlerRigidity.HolomorphicFlowAtlas

/-!
# Holomorphic exponential coordinates for a flat Kähler metric

The pullback metric on the whole exponential domain is constant by the
flat Jacobi equation. The lifted parallel complex structure is therefore
constant as well. An orthonormal complex frame then gives a simultaneous
holomorphic and metric parametrization in all dimensions.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter PoincareMT PoincareMT.RiemannianMetric
open scoped Manifold ContDiff Topology Bundle ComplexConjugate

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "IR" => 𝓡 m

/-- A complex structure acts as the imaginary unit. -/
@[instance_reducible] private def frameModule (J : E →L[ℝ] E) (hsq : ∀ v : E, J (J v) = -v) :
    Module ℂ E where
  smul z v := z.re • v + z.im • J v
  one_smul v := by
    change (1 : ℂ).re • v + (1 : ℂ).im • J v = v
    simp
  mul_smul z w v := by
    change (z*w).re • v + (z*w).im • J v =
      z.re • (w.re • v + w.im • J v) + z.im • J (w.re • v + w.im • J v)
    rw [map_add, map_smul, map_smul, hsq, Complex.mul_re, Complex.mul_im]
    module
  smul_zero z := by
    change z.re • (0 : E) + z.im • J 0 = 0
    simp
  smul_add z v w := by
    change z.re • (v+w) + z.im • J (v+w) = (z.re • v + z.im • J v) + (z.re • w + z.im • J w)
    rw [map_add]
    module
  add_smul z w v := by
    change (z+w).re • v + (z+w).im • J v = (z.re • v + z.im • J v) + (w.re • v + w.im • J v)
    rw [Complex.add_re, Complex.add_im]
    module
  zero_smul v := by
    change (0 : ℂ).re • v + (0 : ℂ).im • J v = 0
    simp

/-- Diagonalization takes place with the norm induced by the Hermitian
form. Restriction of scalars is done only after leaving this local scope. -/
private theorem orthonormal_complex_frame {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (hdim : Module.finrank ℂ V = n)
    (h : InnerProductSpace.Core ℂ V) :
    ∃ A : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] V,
      ∀ z w, (h.inner (A z) (A w)).re = inner ℝ z w := by
  subst n
  let _ : InnerProductSpace.Core ℂ V := h
  let _ : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore h.toCore
  let B := (stdOrthonormalBasis ℂ V).repr.symm
  refine ⟨B.toLinearEquiv, fun z w => ?_⟩
  refine (congrArg Complex.re (B.inner_map_map z w)).trans ?_
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
  rfl

/-- Every tangent space admits a complex orthonormal frame. This is a
linear fact independent of regularity or invertibility of any chart. -/
theorem hermitian_frame (hdim : m = 2*n) (q : X) :
    ∃ L : EuclideanSpace ℂ (Fin n) ≃L[ℝ] E,
      (∀ v w, g.inner q (L v) (L w) = inner ℝ v w) ∧
      ∀ v, L (Complex.I • v) = K.J q (L v) := by
  let J : E →L[ℝ] E := K.J q
  let : Module ℂ E := frameModule J (K.sq q)
  have hsmul (a : ℂ) (v : E) : a • v = a.re • v + a.im • J v := rfl
  let : IsScalarTower ℝ ℂ E := by
    constructor
    intro r z v
    rw [hsmul, hsmul, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul,
      smul_add, smul_smul, smul_smul]
  let : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
  have hdim' : Module.finrank ℂ E = n := by
    have hh := Module.finrank_mul_finrank ℝ ℂ E
    rw [Complex.finrank_real_complex, finrank_euclideanSpace, Fintype.card_fin] at hh
    omega
  have hsq (u : E) : J (J u) = -u := K.sq q u
  let h : InnerProductSpace.Core ℂ E := {
    inner := fun u v => ⟨g.inner q u v, g.inner q (J u) v⟩
    conj_inner_symm := by
      intro u v
      apply Complex.ext
      · exact g.symm q _ _
      · change -g.inner q (K.J q v) u = _
        rw [g.symm q (K.J q v), ← K.skew]
        rfl
    re_inner_nonneg := by
      intro u
      change 0 ≤ g.inner q u u
      by_cases h : u = 0
      · simp [h]
      exact (g.pos q _ h).le
    add_left := by
      intro u v w
      apply Complex.ext <;> simp [add_apply]
    smul_left := by
      intro u v a
      apply Complex.ext <;>
        simp only [hsmul, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
          hsq, map_neg, neg_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im] <;> ring
    definite := by
      intro u hu
      by_contra h
      exact (g.pos q _ h).ne' (congrArg Complex.re hu) }
  obtain ⟨A,hA⟩ := orthonormal_complex_frame hdim' h
  refine ⟨(A.restrictScalars ℝ).toContinuousLinearEquiv, hA, ?_⟩
  intro v
  change A (Complex.I • v) = J (A v)
  rw [map_smul, hsmul]
  simp

private theorem flat_local_isometry_branch {q : X} {e : E → X}
    (he : ContMDiff IR IR ∞ e)
    (hmet : ∀ z u w : E, g.inner (e z) (mfderiv IR IR e z u)
      (mfderiv IR IR e z w) = g.inner q u w) :
    IsLocalDiffeomorph IR IR ∞ e := by
  intro z
  let A : E →L[ℝ] E := mfderiv IR IR e z
  have hi : Function.Injective A := by
    intro u w huw
    by_contra hne
    have hh := hmet z (u-w) (u-w)
    have hz : A (u-w) = 0 := by rw [map_sub, huw, sub_self]
    exact (g.pos q (u-w) (sub_ne_zero.mpr hne)).ne'
      (hh.symm.trans (by change g.inner (e z) (A (u-w)) (A (u-w)) = _; simp [hz]))
  have hs : Function.Surjective A := LinearMap.injective_iff_surjective.mp
    (show Function.Injective A.toLinearMap from hi)
  have hA : (mfderiv IR IR e z).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr hs), rfl⟩
  obtain ⟨B,hz,_,heB,hB,hBi⟩ := exists_smooth_inverse_branch isOpen_univ he.contMDiffOn
    (mem_univ z) hA
  let φ : PartialDiffeomorph IR IR E X ∞ := {
    toPartialEquiv := B.toPartialEquiv
    open_source := B.open_source
    open_target := B.open_target
    contMDiffOn_toFun := hB
    contMDiffOn_invFun := hBi }
  exact ⟨φ,hz,heB⟩

/-- In a constant metric the Koszul identity kills all connection
coefficients on constant fields. -/
private theorem flat_connection {G : RiemannianMetric m E}
    (D' : LeviCivitaData G) (hc : ∀ x u v : E, G.inner x u v = G.inner 0 u v)
    (x u v : E) : D'.euclideanConnection u v x = 0 := by
  have hzero (a b : E) : fderiv ℝ (fun y => G.inner y a b) x = 0 := by
    rw [show (fun y => G.inner y a b) = (fun _ : E => G.inner 0 a b) from
      funext (fun y => hc y a b)]
    simp
  apply (G.inner_isInvertible x).injective
  ext w
  have h := D'.inner_connection_const x u v w
  rw [hzero, hzero, hzero] at h
  simp only [zero_apply, add_zero, sub_zero] at h
  rw [map_zero, zero_apply]
  unfold LeviCivitaData.euclideanConnection
  linarith only [h]

/-- A parallel endomorphism on a vector space with constant metric is
constant in the standard trivialization. -/
private theorem constant_flat_structure {G : RiemannianMetric m E}
    {D' : LeviCivitaData G} (J : ParallelComplexStructure D')
    (hc : ∀ x u v : E, G.inner x u v = G.inner 0 u v)
    (v x : E) : J.J x v = J.J 0 v := by
  let W : E → E := fun y => J.J y v
  have hs : Differentiable ℝ W := by
    intro y
    have hh := J.smooth (fun _ => v) y
      (contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const)
    exact (contMDiffAt_vectorSpace_iff_contDiffAt.mp hh).differentiableAt (by simp)
  apply is_const_of_fderiv_eq_zero hs _ x 0
  intro y
  apply ContinuousLinearMap.ext
  intro u
  have hh := J.parallel (fun _ => v) y
    (contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const) u
  change D'.connection W y u = J.J y (D'.euclideanConnection u v y) at hh
  rw [D'.connection_eq_fderiv_add (hs y), flat_connection D' hc, flat_connection D' hc,
    map_zero, add_zero] at hh
  exact hh

end KahlerRigidity.Liu.ParallelComplexStructure

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => EuclideanSpace ℂ (Fin n)
local notation "IR" => 𝓡 m

/-- The complete exponential of a flat Kähler metric admits simultaneous
holomorphic and orthonormal coordinates on its full tangent space. -/
theorem flat_holomorphic_exponential (ha : K.AtlasCompatible n) (hdim : m = 2*n)
    (hc : MetricComplete g)
    (hflat : ∀ p (u v w z : TangentSpace (𝓡 m) p), D.curvatureTensor p u v w z = 0)
    (q : X) :
    ∃ L : EuclideanSpace ℂ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
      (∀ v w, g.inner q (L v) (L w) = inner ℝ v w) ∧
      let F := g.globalExponential hc q ∘ L
      F 0 = q ∧ MDifferentiable 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) 𝓘(ℂ, Fin n → ℂ) F := by
  let e := g.globalExponential hc q
  have h := g.globalExponential_of_zero_curvature D hc hflat q
  have hmet : ∀ z u w : E, g.inner (e z) (mfderiv IR IR e z u)
      (mfderiv IR IR e z w) = g.inner q u w := fun z => (h z).2
  have he : IsLocalDiffeomorph IR IR ∞ e :=
    flat_local_isometry_branch (fun z => (h z).1) hmet
  let G := g.pullbackOfLocalDiffeomorph e he
  let J := K.pullback he G.leviCivitaData
  have hm (x u v : E) : G.inner x u v = g.inner q u v := hmet x u v
  have hcst (x u v : E) : G.inner x u v = G.inner 0 u v :=
    (hm x u v).trans (hm 0 u v).symm
  obtain ⟨L,hL,hJ⟩ := J.hermitian_frame hdim 0
  refine ⟨L,fun v w => (hm 0 (L v) (L w)).symm.trans (hL v w),?_⟩
  intro F
  constructor
  · obtain ⟨_,_,h0,_,_,_,heq⟩ := g.exists_exponential_chart_eq_globalExponential_nhds hc q
    change g.globalExponential hc q (L 0) = q
    rw [map_zero, heq.self_of_nhds, h0]
  intro z
  have hLd : MDifferentiableAt 𝓘(ℝ, V) IR L z :=
    mdifferentiableAt_iff_differentiableAt.mpr L.differentiable.differentiableAt
  have hed := he.mdifferentiable (by simp) (L z)
  apply ParallelTranslation.holomorphic_parametrization K ha (hed.comp z hLd)
  intro v
  rw [mfderiv_comp z hed hLd, mfderiv_eq_fderiv, L.fderiv]
  change mfderiv IR IR e (L z) (L (Complex.I • v)) =
    K.J (e (L z)) (mfderiv IR IR e (L z) (L v))
  rw [hJ, ← constant_flat_structure J hcst (L v) (L z)]
  exact K.liftedJ_intertwines he (L z) (L v)

end KahlerRigidity.Liu.ParallelComplexStructure
