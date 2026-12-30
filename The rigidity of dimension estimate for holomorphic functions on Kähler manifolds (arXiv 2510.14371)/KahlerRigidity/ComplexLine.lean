import KahlerRigidity.ParallelTranslation
import KahlerRigidity.LinearIsometry

/-!
# Splitting off the complex coordinate of a linear growth function

For a nonconstant holomorphic function of linear growth the real and
imaginary gradients have equal constant length and are orthogonal.
After normalization their flows give an exact metric product with the
complex line, with the fiber taken at any prescribed point.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open PoincareMT PoincareMT.RiemannianMetric Set
open scoped Manifold ContDiff Topology Bundle ENNReal

namespace KahlerRigidity

namespace ParallelTranslation

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} {u v : X → ℝ}

theorem pair_distance (T : ParallelTranslation D u)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (x y : X) (h : u x = u y) (a b : ℝ) :
    dist (T.flow a x) (T.flow b y)^2 = dist x y^2 + (a-b)^2 := by
  rw [T.dist_sq hc hd, dist_comm (T.flow a x), T.dist_sq hc hd, T.time, h, dist_comm y]
  ring

/-- The two inverse flows recover the horizontal point uniquely. -/
theorem split_pair (U : ParallelTranslation D u) (V : ParallelTranslation D v)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (ho : ∀ x, g.inner x (D.gradient u x) (D.gradient v x) = 0) (p : X) :
    ∃ e : ({x : X // u x = u p ∧ v x = v p} × ℂ) ≃ X,
      (∀ x, e (x,0) = x.val) ∧
      (∀ x z, u (e (x,z)) = u p + z.re ∧ v (e (x,z)) = v p + z.im) ∧
      (∀ x y z w, dist (e (x,z)) (e (y,w))^2 = dist x y^2 + dist z w^2) ∧
      ∀ x z, e (x,z) = V.flow z.im (U.flow z.re x.val) := by
  let Y := {x : X // u x = u p ∧ v x = v p}
  have h₁ := V.preserves U.potential ho
  have h₂ := U.preserves V.potential (fun x => (g.symm x _ _).trans (ho x))
  let F := fun z : Y × ℂ => V.flow z.2.im (U.flow z.2.re z.1.val)
  have hcoord (x : Y) (z : ℂ) :
      u (F (x,z)) = u p + z.re ∧ v (F (x,z)) = v p + z.im := by
    simp only [F,h₁,V.time,U.time,h₂,x.property.1,x.property.2,and_self]
  have hlen (x y : Y) (z w : ℂ) :
      dist (F (x,z)) (F (y,w))^2 = dist x y^2 + dist z w^2 := by
    have ht : v (U.flow z.re x.val) = v (U.flow w.re y.val) := by
      rw [h₂,h₂,x.property.2,y.property.2]
    unfold F
    rw [V.pair_distance hc hd _ _ ht, U.pair_distance hc hd _ _
      (x.property.1.trans y.property.1.symm), dist_eq_norm z,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    rw [Subtype.dist_eq]
    ring
  have hi : Function.Injective F := by
    rintro ⟨x,z⟩ ⟨y,w⟩ h
    have he := hlen x y z w
    rw [h, dist_self, zero_pow (by decide)] at he
    have hxy : x = y := dist_eq_zero.mp (by nlinarith [sq_nonneg (dist z w)])
    have hzw : z = w := dist_eq_zero.mp (by nlinarith [sq_nonneg (dist x y)])
    rw [hxy,hzw]
  have hs : Function.Surjective F := by
    intro q
    let z : ℂ := ⟨u q - u p, v q - v p⟩
    let x := U.flow (-z.re) (V.flow (-z.im) q)
    have hx : u x = u p ∧ v x = v p := by
      simp only [x,U.time,h₁,h₂,V.time,z]
      constructor <;> ring
    refine ⟨(⟨x,hx⟩,z),?_⟩
    change V.flow z.im (U.flow z.re x) = q
    unfold x
    rw [← U.add,add_neg_cancel,U.zero,← V.add,add_neg_cancel,V.zero]
  refine ⟨Equiv.ofBijective F ⟨hi,hs⟩,?_,hcoord,hlen,fun _ _ => rfl⟩
  intro x
  change V.flow 0 (U.flow 0 x.val) = _
  rw [U.zero,V.zero]

end ParallelTranslation

namespace Liu.ParallelComplexStructure

open CheegerColding

variable {m n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X] [NoncompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X} {f : X → ℂ}

/-- A zero derivative would force constancy along every exponential ray. -/
theorem positive_linear_gradient
    (ha : K.AtlasCompatible n) (hm : 0 < m)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hf : f ∈ O n p 1)
    (hne : ∃ q, f q ≠ f p) :
    0 < g.inner p (D.gradient (fun z => (f z).re) p) (D.gradient (fun z => (f z).re) p) := by
  obtain ⟨hs,hl⟩ := K.smooth_and_linear ha hf.1
  obtain ⟨hu,hv⟩ := smooth_parts hs
  have hcr := K.isCR_of_mvfderiv hs hl
  have hh := K.laplacian_pair hu hv hcr
  have hn := K.linear_gradient_constant ha hm hc hd hb hf
  have hvn (x y : X) :
      g.inner x (D.gradient (fun z => (f z).im) x) (D.gradient (fun z => (f z).im) x) =
      g.inner y (D.gradient (fun z => (f z).im) y) (D.gradient (fun z => (f z).im) y) := by
    rw [K.gradient_im hcr, K.isometry, K.isometry]
    exact hn x y
  apply g.pos
  intro hz
  obtain ⟨q,hq⟩ := hne
  obtain ⟨w,rfl⟩ := globalExponential_surjective g hc p q
  apply hq
  have hu' := affine_globalExponential g D hc (K.ricci_nonneg hb) p _ hu
    (fun x => (hh x).1) hn w
  have hv' := affine_globalExponential g D hc (K.ricci_nonneg hb) p _ hv
    (fun x => (hh x).2) hvn w
  rw [← D.inner_gradient,hz,map_zero] at hu'
  rw [← D.inner_gradient,K.gradient_im hcr] at hv'
  apply Complex.ext
  · simpa using hu'
  · simpa [hz] using hv'

/-- Normalize without changing the fibers, and integrate both gradients. -/
theorem linear_translations
    (ha : K.AtlasCompatible n) (hm : 0 < m)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hf : f ∈ O n p 1)
    (hne : ∃ q, f q ≠ f p) :
    ∃ c : ℝ, 0 < c ∧
      Nonempty (ParallelTranslation D (fun x => c * (f x).re)) ∧
      Nonempty (ParallelTranslation D (fun x => c * (f x).im)) ∧
      ∀ x, D.gradient (fun y => c * (f y).im) x =
        K.J x (D.gradient (fun y => c * (f y).re) x) := by
  let u := fun x => (f x).re
  let a := g.inner p (D.gradient u p) (D.gradient u p)
  have ha' : 0 < a := K.positive_linear_gradient ha hm hc hd hb hf hne
  let c := (Real.sqrt a)⁻¹
  have hcf : (fun x => (c : ℂ) * f x) ∈ O n p 1 := (O n p 1).smul_mem (c : ℂ) hf
  have hnorm := K.linear_gradient_constant ha hm hc hd hb hf
  obtain ⟨hs,hl⟩ := K.smooth_and_linear ha hcf.1
  obtain ⟨hu,hv⟩ := smooth_parts hs
  have hcr := K.isCR_of_mvfderiv hs hl
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero] at hu hv hcr
  have hh := K.laplacian_pair hu hv hcr
  have hgu : HasUnitGradient D (fun x => c * (f x).re) := by
    intro x
    have he : D.gradient (fun y => c * (f y).re) x = c • D.gradient u x := by
      apply (g.inner_isInvertible x).injective
      ext w
      rw [D.inner_gradient, mvfderiv_const_mul, map_smul, smul_apply, smul_eq_mul,
        D.inner_gradient]
    rw [he, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    change c * (c * g.inner x (D.gradient u x) (D.gradient u x)) = 1
    rw [show g.inner x (D.gradient u x) (D.gradient u x) = a from hnorm x p,
      ← mul_assoc, ← pow_two, show c^2 = a⁻¹ by unfold c; rw [inv_pow, Real.sq_sqrt ha'.le],
      inv_mul_cancel₀ ha'.ne']
  have hgv : HasUnitGradient D (fun x => c * (f x).im) := by
    intro x
    rw [K.gradient_im hcr, K.isometry]
    exact hgu x
  refine ⟨c,inv_pos.mpr (Real.sqrt_pos.mpr ha'),?_,?_,fun x => congrFun (K.gradient_im hcr) x⟩
  · exact ParallelTranslation.exists_of_parallel hc hu hgu
      (D.hessian_eq_zero_of_harmonic_of_constant_normSq hu (K.ricci_nonneg hb)
        (fun x => (hh x).1) hgu)
  · exact ParallelTranslation.exists_of_parallel hc hv hgv
      (D.hessian_eq_zero_of_harmonic_of_constant_normSq hv (K.ricci_nonneg hb)
        (fun x => (hh x).2) hgv)

/-- Every nonconstant linear growth holomorphic function gives an exact
metric splitting, even without simple connectedness. The horizontal
factor is the actual level set through the specified point. -/
theorem linear_metric_splitting
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hf : f ∈ O n p 1)
    (hne : ∃ q, f q ≠ f p) :
    ∃ c : ℝ, 0 < c ∧ ∃ e : ({x : X // f x = f p} × ℂ) ≃ X,
      (∀ x, e (x,0) = x.val) ∧
      (∀ x z, (c : ℂ) * (f (e (x,z)) - f p) = z) ∧
      ∀ x y z w, dist (e (x,z)) (e (y,w))^2 = dist x y^2 + dist z w^2 := by
  obtain ⟨c,hc',⟨U⟩,⟨V⟩,hJ⟩ := K.linear_translations ha (by omega) hc hd hb hf hne
  let u := fun x => c * (f x).re
  let v := fun x => c * (f x).im
  have ho (x : X) : g.inner x (D.gradient u x) (D.gradient v x) = 0 := by
    have h := K.skew x (D.gradient u x) (D.gradient u x)
    rw [g.symm x (K.J x _)] at h
    rw [show D.gradient v x = K.J x (D.gradient u x) from hJ x]
    linarith only [h]
  obtain ⟨e,he,hcoord,hdist,_⟩ := U.split_pair V hc hd ho p
  let b : {x : X // f x = f p} ≃ {x : X // u x = u p ∧ v x = v p} :=
    Equiv.subtypeEquivRight fun x => by
      change f x = f p ↔ c * (f x).re = c * (f p).re ∧ c * (f x).im = c * (f p).im
      rw [mul_right_inj' hc'.ne',mul_right_inj' hc'.ne']
      exact Complex.ext_iff
  refine ⟨c,hc',(b.prodCongr (Equiv.refl ℂ)).trans e,fun x => he (b x),?_,
    fun x y z w => hdist (b x) (b y) z w⟩
  intro x z
  obtain ⟨h₁,h₂⟩ := hcoord (b x) z
  change (c : ℂ) * (f (e (b x,z)) - f p) = z
  apply Complex.ext <;>
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.sub_re,Complex.sub_im,zero_mul,add_zero,sub_zero,mul_sub] <;>
    linarith only [h₁,h₂]

end Liu.ParallelComplexStructure

end KahlerRigidity
