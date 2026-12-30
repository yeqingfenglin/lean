import KahlerRigidity.CheegerColding.LinearUniformization
import KahlerRigidity.Dichotomy

/-!
# Metric rigidity at the linear growth threshold

In the linear case affine coordinates along geodesics give more than a
biholomorphism. In these coordinates the lengths of radial segments are
homogeneous about *every* base point. The triangle inequality then implies
translation invariance. The metric at one point determines a Hermitian form
on the coordinate space, and a single linear change of coordinates makes the
biholomorphism isometric.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open PoincareMT Filter MeasureTheory Metric Set
open scoped Manifold ContDiff Bundle Topology ENNReal ComplexConjugate

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding

section Translation

/-- A metric homogeneous on all rays about each center is invariant under
translations. Compare the short segment starting at `x` to a fraction `t`
of the segment ending at `y + t⁻¹ • w`, and let `t` decrease to zero. -/
private theorem translate_length {V : Type*} [AddCommGroup V] [Module ℝ V]
    {X : Type*} [MetricSpace X] (G : V → X)
    (rad : ∀ x w : V, ∀ t : ℝ, 0 < t →
      dist (G x) (G (x + t • w)) = t * dist (G x) (G (x+w))) (x y w : V) :
    dist (G x) (G (x+w)) = dist (G y) (G (y+w)) := by
  suffices h : ∀ a b : V, dist (G a) (G (a+w)) ≤ dist (G b) (G (b+w)) from
    le_antisymm (h x y) (h y x)
  intro a b
  have ht : Tendsto (fun t : ℝ => dist (G b) (G (b+w)) +
      t * (dist (G a) (G b) + dist (G (a+w)) (G (b+w))))
      (𝓝[>] 0) (𝓝 (dist (G b) (G (b+w)))) := by
    simpa using! (continuous_const.add (continuous_id.mul continuous_const) :
      Continuous (fun t : ℝ => dist (G b) (G (b+w)) +
        t * (dist (G a) (G b) + dist (G (a+w)) (G (b+w))))).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have he : a + t • (b - a + t⁻¹ • w) = a + w + t • (b - a) := by
    rw [smul_add, smul_inv_smul₀ ht.ne']
    abel
  have h := rad a (b - a + t⁻¹ • w) t ht
  rw [he, ← add_assoc a (b-a), add_sub_cancel] at h
  have h' := rad (a+w) (b-a) t ht
  rw [show a+w+(b-a) = b+w by abel] at h'
  have h'' := rad b w t⁻¹ (inv_pos.mpr ht)
  have htri := mul_le_mul_of_nonneg_left
    (dist_triangle (G a) (G b) (G (b + t⁻¹ • w))) ht.le
  rw [h'', mul_add, mul_inv_cancel_left₀ ht.ne'] at htri
  linarith only [h, h', htri, dist_triangle_right (G a) (G (a+w)) (G (a+w+t • (b-a)))]

end Translation

/-- Diagonalize a positive Hermitian form algebraically. The new norm
structure is kept local to the abstract vector space in this lemma. -/
private theorem orthonormal_change {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {n : ℕ} (hdim : Module.finrank ℂ V = n)
    (h : InnerProductSpace.Core ℂ V) :
    ∃ A : (Fin n → ℂ) ≃ₗ[ℂ] V, ∀ z, Real.sqrt (h.inner (A z) (A z)).re =
      ‖(EuclideanSpace.equiv (Fin n) ℂ).symm z‖ := by
  subst n
  let _ : InnerProductSpace.Core ℂ V := h
  let _ : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore h.toCore
  let B := (stdOrthonormalBasis ℂ V).repr.symm
  refine ⟨(EuclideanSpace.equiv _ ℂ).symm.toLinearEquiv.trans B.toLinearEquiv, fun z => ?_⟩
  exact B.norm_map _

variable {m n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

local notation "E" => (Fin n → ℂ)
local notation "T" x:max => TangentSpace (𝓡 (m+1)) x

/-- The Hermitian form of the metric, carried to the target by
the inverse of a complex-linear differential. -/
@[instance_reducible] private def metricForm (x : X) (B : E ≃ₗ[ℝ] T x)
    (hJ : ∀ v, B (Complex.I • v) = K.J x (B v)) :
    InnerProductSpace.Core ℂ E where
  inner u v := ⟨g.inner x (B u) (B v), g.inner x (K.J x (B u)) (B v)⟩
  conj_inner_symm u v := by
    apply Complex.ext
    · exact g.symm x _ _
    · change -g.inner x (K.J x (B v)) (B u) = _
      rw [g.symm x (K.J x (B v)), ← K.skew]
  re_inner_nonneg u := by
    change 0 ≤ g.inner x (B u) (B u)
    by_cases h : B u = 0
    · simp [h]
    exact (g.pos x _ h).le
  add_left u v w := by
    apply Complex.ext <;> simp [add_apply]
  smul_left u v a := by
    have h : B (a • u) = a.re • B u + a.im • K.J x (B u) := by
      conv_lhs => rw [← Complex.re_add_im a, add_smul, mul_smul, Complex.coe_smul,
        Complex.coe_smul, map_add, map_smul, map_smul, hJ]
    apply Complex.ext <;>
      simp only [h, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, K.sq,
        map_neg, neg_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;>
      ring
  definite u hu := by
    by_contra h
    have hpos := g.pos x (B u) (by simpa using h)
    exact hpos.ne' (congrArg Complex.re hu)

/-- The derivative of a linear-growth function recovers its increment
along the canonical exponential, with real and imaginary parts taken
along the very same geodesic. -/
private theorem coordinate_exp [NoncompactSpace X]
    (ha : K.AtlasCompatible n) (hm : 0 < m)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) {f : X → ℂ} (hf : f ∈ O n p 1)
    (x : X) (w : T x) :
    f (g.globalExponential hc x w) = f x + mvfderiv (𝓡 (m+1)) f x w := by
  obtain ⟨hs, hl⟩ := K.smooth_and_linear ha hf.1
  obtain ⟨hu,hv⟩ := smooth_parts hs
  have hcr := K.isCR_of_mvfderiv hs hl
  have hh := K.laplacian_pair hu hv hcr
  have hn := K.linear_gradient_constant ha hm hc hd hb hf
  have hvn (a b : X) :
      g.inner a (D.gradient (fun y => (f y).im) a) (D.gradient (fun y => (f y).im) a) =
      g.inner b (D.gradient (fun y => (f y).im) b) (D.gradient (fun y => (f y).im) b) := by
    rw [K.gradient_im hcr, K.isometry, K.isometry]
    exact hn a b
  have hpart (L : ℂ →L[ℝ] ℝ) :
      mvfderiv (𝓡 (m+1)) (L ∘ f) x w = L (mvfderiv (𝓡 (m+1)) f x w) := by
    rw [mvfderiv_comp x L.differentiableAt.mdifferentiableAt
      ((hs x).mdifferentiableAt (by simp))]
    simp only [ContinuousLinearMap.comp_apply, mvfderiv, mfderiv_eq_fderiv,
      ContinuousLinearMap.fderiv]
    rfl
  apply Complex.ext
  · rw [Complex.add_re]
    change _ = _ + Complex.reCLM _
    rw [← hpart]
    exact affine_globalExponential g D hc (K.ricci_nonneg hb) x _ hu
      (fun y => (hh y).1) hn w
  · rw [Complex.add_im]
    change _ = _ + Complex.imCLM _
    rw [← hpart]
    exact affine_globalExponential g D hc (K.ricci_nonneg hb) x _ hv
      (fun y => (hh y).2) hvn w

/-- Complete minimizing geodesics give exponential parameters of
exactly the prescribed metric length. -/
private theorem minimizing_parameter
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (x y : X) :
    ∃ v : T x, g.globalExponential hc x v = y ∧ g.tangentNorm x v = dist x y := by
  obtain ⟨ε, hε, γ, hγ, h₀, h₁, hmin⟩ :=
    g.exists_minimizing_geodesic_of_metricComplete hc x y
  have h0 : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
  have hv := (hγ.hasDerivAt_chart_at h0 x
      (by simpa only [h₀] using mem_extChartAt_source x)).1
  have hseg : g.IsGeodesicOn γ (Icc (0 : ℝ) 1) := by
    intro t ht
    exact hγ t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨_, (g.globalExponential_eq_endpoint hc x _ hseg h₀ hv).trans h₁, ?_⟩
  rw [hd, ← hγ.initial_tangentNorm_eq_of_edist_segment hε h₀ hv hmin]
  exact (ENNReal.toReal_ofReal (show 0 ≤ g.tangentNorm x _ from Real.sqrt_nonneg _)).symm

/-- At any center the length of *every* displacement in the image
coordinates is measured by the inverse of the same differential. -/
private theorem metric_differential [NoncompactSpace X]
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (F : X ≃ E)
    (hf : ∀ j, (fun y => F y j) ∈ O n p 1) (x : X) :
    ∃ B : E ≃ₗ[ℝ] T x, (∀ v, B (Complex.I • v) = K.J x (B v)) ∧
      ∀ y : X, dist x y = g.tangentNorm x (B (F y - F x)) := by
  let L : T x →ₗ[ℝ] E :=
    LinearMap.pi fun j => (mvfderiv (𝓡 (m+1)) (fun y => F y j) x).toLinearMap
  have hr (v : T x) : F (g.globalExponential hc x v) = F x + L v := by
    funext j
    exact K.coordinate_exp ha (by omega) hc hd hb (hf j) x v
  have hs : Function.Surjective L := by
    intro z
    obtain ⟨v, hv, _⟩ := minimizing_parameter hc hd x (F.symm (F x + z))
    have h := hr v
    rw [hv, F.apply_symm_apply] at h
    exact ⟨v, add_left_cancel h.symm⟩
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+1))) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace, Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex,hdim,mul_comm]
  have hi : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hs
  let A := LinearEquiv.ofBijective L ⟨hi,hs⟩
  refine ⟨A.symm, fun v => A.injective ?_, fun y => ?_⟩
  · have hJ (w : T x) : A (K.J x w) = Complex.I • A w := by
      funext j
      exact (K.smooth_and_linear ha (hf j).1).2 x w
    rw [hJ, A.apply_symm_apply, A.apply_symm_apply]
  · obtain ⟨v, hv, hvd⟩ := minimizing_parameter hc hd x y
    have h : F y = F x + A v := hv ▸ hr v
    rw [h, add_sub_cancel_left, A.symm_apply_apply, hvd]

/-- Center-independent lengths of displacements in the image. -/
private theorem linear_length [NoncompactSpace X]
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (F : X ≃ E)
    (hf : ∀ j, (fun y => F y j) ∈ O n p 1) :
    ∃ A : E ≃ₗ[ℂ] E, ∀ a b : E,
      dist (F.symm (F p + A a)) (F.symm (F p + A b)) =
      ‖(EuclideanSpace.equiv (Fin n) ℂ).symm (b-a)‖ := by
  have hdif := K.metric_differential ha hdim hc hd hb F hf
  have rad (x w : E) (t : ℝ) (ht : 0 < t) :
      dist (F.symm x) (F.symm (x+t • w)) = t * dist (F.symm x) (F.symm (x+w)) := by
    obtain ⟨B, _, h⟩ := hdif (F.symm x)
    rw [h,h (F.symm (x+w)),F.apply_symm_apply,F.apply_symm_apply,F.apply_symm_apply,
      add_sub_cancel_left,add_sub_cancel_left,map_smul]
    unfold RiemannianMetric.tangentNorm
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht.le]
  obtain ⟨B,hJ,h⟩ := hdif p
  obtain ⟨A,hA⟩ := orthonormal_change (n := n)
    (by simp) (K.metricForm p B hJ)
  refine ⟨A,fun a b => ?_⟩
  have ht := translate_length F.symm rad (F p + A a) (F p) (A (b-a))
  rw [show F p + A a + A (b-a) = F p + A b by rw [map_sub]; abel,
    F.symm_apply_apply, h, F.apply_symm_apply, add_sub_cancel_left] at ht
  exact ht.trans (hA _)

omit [ConnectedSpace X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
/-- A linear change in the target preserves holomorphicity of both
directions. With the length identity it yields a centered isometry. -/
private theorem flat_of_length (F : X ≃ E)
    (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) F)
    (hi : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) F.symm)
    (A : E ≃ₗ[ℂ] E) (hlen : ∀ a b : E,
      dist (F.symm (F p + A a)) (F.symm (F p + A b)) =
      ‖(EuclideanSpace.equiv (Fin n) ℂ).symm (b-a)‖) : FlatAt n p := by
  let L := EuclideanSpace.equiv (Fin n) ℂ
  let e : EuclideanSpace ℂ (Fin n) ≃ X :=
    { toFun := fun z => F.symm (F p + A (L z))
      invFun := fun y => L.symm (A.symm (F y - F p))
      left_inv := fun z => by simp
      right_inv := fun y => by simp }
  have hiso : Isometry e := by
    apply Isometry.of_dist_eq
    intro z w
    change dist (F.symm (F p + A (L z))) (F.symm (F p + A (L w))) = _
    rw [hlen, ← map_sub, dist_comm z, dist_eq_norm]
    exact congrArg norm (L.symm_apply_apply (w-z))
  let U : EuclideanSpace ℂ (Fin n) ≃ᵢ X := ⟨e,hiso⟩
  refine ⟨U,?_,?_,?_⟩
  · change F.symm (F p + A (L 0)) = p
    simp
  · have h : Differentiable ℂ (fun z : E => F p + A z) :=
      (differentiable_const (F p)).add A.toContinuousLinearEquiv.differentiable
    exact hi.comp h.mdifferentiable
  · have h : Differentiable ℂ (fun z : E => A.symm (z - F p)) :=
      A.symm.toContinuousLinearEquiv.differentiable.comp
        (differentiable_id.sub_const _)
    exact h.mdifferentiable.comp hf

/-- At order one the linear threshold already gives a biholomorphic
isometry. No covering space or splitting hypothesis is required. -/
theorem linear_growth_isometry
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : n + 1 ≤ Module.finrank ℂ (O n p 1)) : FlatAt n p := by
  have h₃ : N₃ n 1 = n := by rw [N₃, Nat.choose_one_right]; omega
  have hs : N₃ n 1 + 1 ≤ Module.finrank ℂ (O n p 1) := by rwa [h₃]
  let _ := noncompact_of_threshold hs
  obtain ⟨F,hf,hbij,hreg⟩ := K.linear_growth_coordinates ha hdim hc hd hb hs
  let e := Equiv.ofBijective F hbij
  obtain ⟨A,hA⟩ := K.linear_length ha hdim hc hd hb e hf
  have h := differentiable_of_coordinates hf
  exact flat_of_length e h (holomorphic_inverse_of_bijective_regular h hbij hreg) A hA

/-- Theorem 1.6 at linear growth, with the paper's exact threshold. -/
theorem theorem_1_6_linear
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : N₂ n 1 + 1 ≤ Module.finrank ℂ (O n p 1)) : FlatAt n p := by
  exact K.linear_growth_isometry ha hdim hc hd hb (by simpa [N₂, N₁] using hsize)

/-- The equality case of Theorem 1.5 for linear growth. -/
theorem linear_dimension_eq_iff
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) :
    Module.finrank ℂ (O n p 1) = N₁ n 1 ↔ FlatAt n p := by
  refine ⟨fun h => K.linear_growth_isometry ha hdim hc hd hb ?_, fun h => h.dimension 1⟩
  rw [h, N₁, Nat.choose_one_right]

end KahlerRigidity.Liu.ParallelComplexStructure
