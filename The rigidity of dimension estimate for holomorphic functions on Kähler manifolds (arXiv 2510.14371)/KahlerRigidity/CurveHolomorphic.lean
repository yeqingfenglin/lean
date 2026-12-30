import KahlerRigidity.FlatCurve
import KahlerRigidity.HolomorphicFlowAtlas

/-!
# A holomorphic exponential parametrization of flat complex curves

We pull the complex structure back along the real local diffeomorphism.
On the oriented tangent plane there are only two orthogonal complex
structures. Continuity on the connected plane fixes the sign globally.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter PoincareMT PoincareMT.RiemannianMetric
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {g : RiemannianMetric 2 X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "IR" => 𝓡 2

private theorem local_isometry_branch {q : X} {e : E → X}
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

private theorem unit_vector (g : RiemannianMetric 2 X) (q : X) :
    ∃ v : E, g.inner q v v = 1 := by
  let : Bundle.RiemannianBundle (TangentSpace IR : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis q
  let i : Fin (Module.finrank ℝ (TangentSpace IR q)) :=
    ⟨0, by change 0 < Module.finrank ℝ E; simp⟩
  refine ⟨b i,?_⟩
  change inner ℝ (b i) (b i) = 1
  simp

/-- The rotated first frame vector is independent of the point of the
exponential plane. This proves constancy without choosing chart orientations. -/
private theorem constant_rotated_vector {q : X} {e : E → X}
    (he : IsLocalDiffeomorph IR IR ∞ e)
    (hmet : ∀ z u w : E, g.inner (e z) (mfderiv IR IR e z u)
      (mfderiv IR IR e z w) = g.inner q u w)
    {v : E} (hv : g.inner q v v = 1) :
    ∃ w : E, g.inner q w w = 1 ∧ g.inner q v w = 0 ∧
      ∀ z : E, mfderiv IR IR e z w = K.J (e z) (mfderiv IR IR e z v) := by
  let W : E → E := fun z => K.liftedJ e z v
  have hi (z : E) : (mfderiv IR IR e z).IsInvertible :=
    ⟨he.mfderivToContinuousLinearEquiv (by simp) z, rfl⟩
  have hW (z : E) : mfderiv IR IR e z (W z) = K.J (e z) (mfderiv IR IR e z v) :=
    K.liftedJ_intertwines he z v
  have hc : Continuous W := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hs := K.liftedJ_smooth he (fun _ => v) z
      (contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const)
    exact (contMDiffAt_vectorSpace_iff_contDiffAt.mp hs).continuousAt
  have hnorm (z : E) : g.inner q (W z) (W z) = 1 := by
    rw [← hmet z, hW, K.isometry, hmet, hv]
  have hperp (z : E) : g.inner q v (W z) = 0 := by
    rw [← hmet z, hW]
    have h := K.skew (e z) (mfderiv IR IR e z v) (mfderiv IR IR e z v)
    rw [g.symm _ (K.J _ _) _] at h
    linarith
  let f : E → ℝ := fun z => g.inner q (W 0) (W z)
  have hf : Continuous f := (g.inner q (W 0)).continuous.comp hc
  have hv₀ : mfderiv IR IR e 0 v ≠ 0 := by
    intro h
    have hh := (hmet 0 v v).trans hv
    simp [h] at hh
  have hspan (z : E) : W z = f z • W 0 := by
    obtain ⟨a,b,hab⟩ := K.curve_tangent_coordinates (e 0)
      (mfderiv IR IR e 0 v) hv₀ (mfderiv IR IR e 0 (W z))
    have heq : W z = a • W 0 + b • v := by
      apply (hi 0).injective
      rw [map_add, map_smul, map_smul, hW 0]
      exact hab
    have hb := hperp z
    rw [heq, map_add, map_smul, map_smul, hperp, hv] at hb
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hb
    rw [hb, zero_smul, add_zero] at heq
    unfold f
    rw [heq, map_smul, hnorm, smul_eq_mul, mul_one]
  have hsign (z : E) : f z = 1 ∨ f z = -1 := by
    have h := hnorm z
    rw [hspan z, map_smul, map_smul, smul_apply, hnorm] at h
    simp only [smul_eq_mul, mul_one] at h
    exact sq_eq_one_iff.mp ((pow_two _).trans h)
  refine ⟨W 0, hnorm 0, hperp 0, ?_⟩
  intro z
  have hfz : f z = 1 := by
    rcases hsign z with h|h
    · exact h
    have h0 : f 0 = 1 := hnorm 0
    obtain ⟨y, hy⟩ := intermediate_value_univ z 0 hf
      (show (0 : ℝ) ∈ Icc (f z) (f 0) by rw [h,h0]; norm_num)
    rcases hsign y with h'|h' <;> linarith
  have heq := hspan z
  rw [hfz,one_smul] at heq
  rw [← heq, hW]

private theorem oriented_frame {q : X} {e : E → X}
    (he : IsLocalDiffeomorph IR IR ∞ e)
    (hmet : ∀ z u w : E, g.inner (e z) (mfderiv IR IR e z u)
      (mfderiv IR IR e z w) = g.inner q u w) :
    ∃ L : ℂ ≃L[ℝ] E, (∀ z t : ℂ, g.inner q (L z) (L t) = inner ℝ z t) ∧
      ∀ y : E, ∀ z : ℂ, mfderiv IR IR e y (L (Complex.I • z)) =
        K.J (e y) (mfderiv IR IR e y (L z)) := by
  obtain ⟨v,hv⟩ := unit_vector g q
  obtain ⟨w,hw,hvw,hJ⟩ := K.constant_rotated_vector he hmet hv
  let A : ℂ →L[ℝ] E := Complex.reCLM.smulRight v + Complex.imCLM.smulRight w
  have hA (z : ℂ) : A z = z.re • v + z.im • w := rfl
  have hwv : g.inner q w v = 0 := (g.symm q w v).trans hvw
  have hinner (z t : ℂ) : g.inner q (A z) (A t) = inner ℝ z t := by
    change g.inner q (A z) (A t) = (t * star z).re
    simp only [hA, map_add, map_smul, add_apply, smul_apply, hw, hv, hvw, hwv,
      smul_eq_mul, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hi : Function.Injective A := by
    intro z t h
    have hh := hinner (z-t) (z-t)
    rw [map_sub,h,sub_self,map_zero] at hh
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp hh.symm)
  have hdim : Module.finrank ℝ ℂ = Module.finrank ℝ E := by
    simp [Complex.finrank_real_complex]
  have hs : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := A.toLinearMap)).mp hi
  refine ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs), hinner, ?_⟩
  intro y z
  change mfderiv IR IR e y (A (Complex.I * z)) = K.J (e y) (mfderiv IR IR e y (A z))
  simp only [hA, Complex.I_mul_re, Complex.I_mul_im, map_add, map_smul,
    hJ, K.sq, neg_smul, smul_neg, map_neg]
  abel

end KahlerRigidity.Liu.ParallelComplexStructure

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  [ChartedSpace (Fin 1 → ℂ) X] [IsManifold 𝓘(ℂ, Fin 1 → ℂ) 1 X]
  {g : RiemannianMetric 2 X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "IR" => 𝓡 2

/-- At the first threshold in complex dimension one, one can choose a
real orthonormal frame at any pole so the resulting exponential from the
complex plane is holomorphic and a real local isometry everywhere. -/
theorem curve_holomorphic_exponential
    (ha : K.AtlasCompatible 1) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) {d : ℕ} {p : X} (hpos : 1 ≤ d)
    (hsize : N₂ 1 d + 1 ≤ Module.finrank ℂ (O 1 p d)) (q : X) :
    ∃ L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ v w : ℂ, g.inner q (L v) (L w) = inner ℝ v w) ∧
      let F := g.globalExponential hc q ∘ L
      F 0 = q ∧ IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ F ∧
      MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 1 → ℂ) F ∧
      ∀ z v w : ℂ, g.inner (F z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) F z v)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) F z w) = inner ℝ v w := by
  let e := g.globalExponential hc q
  have h := K.curve_exponential_isometric_differential ha hc hd hb hpos hsize q
  have hmet : ∀ z u w : E, g.inner (e z) (mfderiv IR IR e z u)
      (mfderiv IR IR e z w) = g.inner q u w := fun z => (h z).2
  have he : IsLocalDiffeomorph IR IR ∞ e :=
    local_isometry_branch (fun z => (h z).1) hmet
  obtain ⟨L,hL,hJ⟩ := K.oriented_frame he hmet
  refine ⟨L,hL,?_⟩
  intro F
  have hL' : IsLocalDiffeomorph 𝓘(ℝ, ℂ) IR ∞ L := L.toDiffeomorph.isLocalDiffeomorph
  have hF : IsLocalDiffeomorph 𝓘(ℝ, ℂ) IR ∞ F := by
    intro z
    exact IsLocalDiffeomorphAt.comp IR X (hL' z) (he (L z))
  have hdiff (z v : ℂ) : mfderiv 𝓘(ℝ, ℂ) IR F z v = mfderiv IR IR e (L z) (L v) := by
    change mfderiv 𝓘(ℝ, ℂ) IR (e ∘ L) z v = _
    rw [mfderiv_comp z (he.mdifferentiable (by simp) (L z))
      (hL'.mdifferentiable (by simp) z), mfderiv_eq_fderiv, L.fderiv]
    rfl
  refine ⟨?_,hF,?_,?_⟩
  · obtain ⟨_,_,h0,_,_,_,heq⟩ := g.exists_exponential_chart_eq_globalExponential_nhds hc q
    change g.globalExponential hc q (L 0) = q
    rw [map_zero, heq.self_of_nhds, h0]
  · intro z
    apply ParallelTranslation.holomorphic_parametrization K ha (hF.mdifferentiable (by simp) z)
    intro v
    rw [hdiff, hdiff]
    exact hJ _ _
  · intro z v w
    rw [hdiff, hdiff]
    exact (hmet (L z) (L v) (L w)).trans (hL v w)

end KahlerRigidity.Liu.ParallelComplexStructure
