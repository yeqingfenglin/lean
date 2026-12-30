/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0 as described in the file LICENSE.
The change from a normalized exponential to the canonical exponential
adapts PoincareLib/Geometry/Riemannian/Comparison/Injectivity/Radius/Nonconjugacy
at commit 62db01af9388dc1d9b56b66d6674f4c09b2318a2.
-/
import KahlerRigidity.ExtremalRays
import PoincareLib.Geometry.Riemannian.Comparison.Injectivity.Radius.Exponential
import PoincareLib.Geometry.Riemannian.Comparison.Volume.Transverse.RadialSystem

/-!
# Curvature and the exponential at the first dimension gap for a complex curve

One null complex line determines the curvature on the whole two-dimensional
tangent space. We integrate the flat Jacobi equation in a parallel frame to
show that the differential of the complete exponential is isometric.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter PoincareMT PoincareMT.RiemannianMetric
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {g : RiemannianMetric 2 X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

/-- A complex line is the entire tangent space in real dimension two. -/
theorem curve_tangent_coordinates (p : X) (u : TangentSpace (𝓡 2) p) (hu : u ≠ 0)
    (w : TangentSpace (𝓡 2) p) : ∃ a b : ℝ, w = a • K.J p u + b • u := by
  let f : Fin 2 → TangentSpace (𝓡 2) p := ![K.J p u, u]
  have hort : g.inner p (K.J p u) u = 0 := by
    have h := K.skew p u u
    rw [g.symm p u (K.J p u)] at h
    linarith
  have hi : LinearIndependent ℝ f := by
    apply linearIndependent_fin2.mpr
    refine ⟨hu, ?_⟩
    intro a ha
    change a • u = K.J p u at ha
    have hp := g.pos p u hu
    rw [← ha, map_smul, smul_apply, smul_eq_mul] at hort
    have ha0 := (mul_eq_zero.mp hort).resolve_right hp.ne'
    rw [ha0, zero_smul] at ha
    have h := K.sq p u
    rw [← ha, map_zero, zero_eq_neg] at h
    exact hu h
  have hdim : Fintype.card (Fin 2) = Module.finrank ℝ (TangentSpace (𝓡 2) p) := by
    change Fintype.card (Fin 2) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))
    simp
  let b := basisOfLinearIndependentOfCardEqFinrank hi hdim
  refine ⟨b.repr w 0, b.repr w 1, ?_⟩
  simpa only [Fin.sum_univ_two, b, coe_basisOfLinearIndependentOfCardEqFinrank, f,
    Matrix.cons_val_zero, Matrix.cons_val_one] using (b.sum_repr w).symm

/-- The vanishing holomorphic sectional curvature of one nonzero vector
forces the full curvature tensor at that point to vanish. -/
theorem curve_curvature_of_null_section (p : X) (u : TangentSpace (𝓡 2) p)
    (hu : u ≠ 0) (hsec : D.sectionalCurvature p u (K.J p u) = 0)
    (v w y z : TangentSpace (𝓡 2) p) : D.curvatureTensor p v w y z = 0 := by
  rw [K.sectional_J] at hsec
  have hz : D.curvatureTensor p (K.J p u) u (K.J p u) u = 0 :=
    (div_eq_zero_iff.mp hsec).resolve_right (pow_ne_zero 2 (g.pos p u hu).ne')
  have hz' : D.curvatureTensor p (K.J p u) u u (K.J p u) = 0 := by
    rw [D.curvatureTensor_swap_last, hz, neg_zero]
  have hpair : D.curvatureTensor p (K.J p u) u y z = 0 := by
    obtain ⟨a,b,rfl⟩ := K.curve_tangent_coordinates p u hu y
    obtain ⟨c,d,rfl⟩ := K.curve_tangent_coordinates p u hu z
    simp only [D.curvatureTensor_add_third, D.curvatureTensor_add_last,
      D.curvatureTensor_smul_third, D.curvatureTensor_smul_last,
      D.curvatureTensor_zero_last, hz, hz', mul_zero, add_zero]
  have hpair' : D.curvatureTensor p u (K.J p u) y z = 0 := by
    rw [D.curvatureTensor_swap_first, hpair, neg_zero]
  obtain ⟨a,b,rfl⟩ := K.curve_tangent_coordinates p u hu v
  obtain ⟨c,d,rfl⟩ := K.curve_tangent_coordinates p u hu w
  simp only [D.curvatureTensor_add_first, D.curvatureTensor_add_second,
    D.curvatureTensor_smul_first, D.curvatureTensor_smul_second,
    D.curvatureTensor_zero_first, hpair, hpair', mul_zero, add_zero]

variable [ConnectedSpace X] [ChartedSpace (Fin 1 → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin 1 → ℂ) 1 X] {d : ℕ} {p : X}

/-- In complex dimension one, the dimension assumption of Theorem 1.6
already implies pointwise flatness at every point for every positive d. -/
theorem curve_curvature_zero
    (ha : K.AtlasCompatible 1) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hpos : 1 ≤ d)
    (hsize : N₂ 1 d + 1 ≤ Module.finrank ℂ (O 1 p d))
    (q : X) (v w y z : TangentSpace (𝓡 2) q) : D.curvatureTensor q v w y z = 0 := by
  obtain ⟨u, hu, hz⟩ := K.null_section_at_every_point ha hc hd hb le_rfl hpos hsize q
  exact K.curve_curvature_of_null_section q u hu hz v w y z

end KahlerRigidity.Liu.ParallelComplexStructure

namespace PoincareMT.RiemannianMetric

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- A Jacobi equation with zero curvature operator integrates twice.
No invertibility is assumed of the terminal differential. -/
private theorem linear_of_jacobi_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E} (hA : A 0 = 0)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ A t)
    (hj : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (deriv A) 0 t) :
    ∀ t ∈ Icc (0 : ℝ) 1, A t = t • A 1 := by
  have hconst (F : ℝ → E) (hF : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F 0 t)
      (t : ℝ) (ht : t ∈ Icc 0 1) : F t = F 0 := by
    have heq := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hF r hr).hasDerivWithinAt)
      (C := 0) (fun _ _ => by simp) (convex_Icc 0 1) (show (0 : ℝ) ∈ Icc 0 1 by simp) ht
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using heq
  have hlin (t : ℝ) (ht : t ∈ Icc 0 1) : A t = t • deriv A 0 := by
    have hder (s : ℝ) (hs' : s ∈ Icc 0 1) :
        HasDerivAt (fun u : ℝ => A u - u • deriv A 0) 0 s := by
      simpa only [hconst _ hj s hs', id_eq, one_smul, sub_self] using!
        (((hs s hs').differentiableAt (by simp)).hasDerivAt.sub
          ((hasDerivAt_id s).smul_const (deriv A 0)))
    simpa only [hA, zero_smul, sub_zero, sub_eq_zero] using hconst _ hder t ht
  intro t ht
  rw [hlin t ht, hlin 1 (by simp), one_smul]

set_option maxHeartbeats 1200000 in
/-- The normalized radial map of a flat metric preserves the metric
on its entire domain ball, including points beyond any cut locus. -/
theorem pullbackCoefficients_eq_inner_of_zero_curvature
    (g : RiemannianMetric n M) (D : LeviCivitaData g)
    (hflat : ∀ x (v w y z : TangentSpace (𝓡 n) x), D.curvatureTensor x v w y z = 0)
    {e : EuclideanSpace ℝ (Fin n) → M} {R : ℝ} (hR : 0 < R)
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hgeo : ∀ v ∈ Metric.ball 0 R,
      g.IsGeodesicOn (fun s : ℝ => e (s • v)) {s | s • v ∈ Metric.ball 0 R})
    (hmetric : ∀ u v, g.pullbackCoefficients e 0 u v = inner ℝ u v)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ Metric.ball 0 R)
    (u v : EuclideanSpace ℝ (Fin n)) :
    g.pullbackCoefficients e θ u v = inner ℝ u v := by
  have hz (x : M) (w : TangentSpace (𝓡 n) x) : g.radialCurvatureOperator x w = 0 := by
    ext z
    rw [g.radialCurvatureOperator_apply D, zero_apply]
    by_contra hne
    exact (g.pos x _ hne).ne' (hflat x z w _ w)
  have h0 := Metric.mem_ball_self (x := (0 : EuclideanSpace ℝ (Fin n))) hR
  have hsub (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : s • θ ∈ Metric.ball 0 R :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin n)) R).smul_mem_of_zero_mem h0 hθ hs
  obtain ⟨P,_,hi,hP,_,hj⟩ := g.exists_radial_parallel_jacobi D Metric.isOpen_ball
    h0 he hgeo hmetric θ zero_lt_one hsub
  let A : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun t => (P t).inverse.comp (t • mfderiv (𝓡 n) (𝓡 n) e (t • θ))
  obtain ⟨hA,hs,hd⟩ := hj
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (deriv A) 0 t := by
    simpa only [A, hz, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
      neg_zero] using hd t ht
  have hlin := linear_of_jacobi_zero (A := A) hA hs hder
  have hpair (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      g.pullbackCoefficients e (t • θ) u v = inner ℝ (A 1 u) (A 1 v) := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hderiv (w : EuclideanSpace ℝ (Fin n)) :
        mfderiv (𝓡 n) (𝓡 n) e (t • θ) w = P t (A 1 w) := by
      have hh := congrArg (fun L => P t (L w)) (hlin t ht')
      change P t ((P t).inverse (t • mfderiv (𝓡 n) (𝓡 n) e (t • θ) w)) =
        P t (t • A 1 w) at hh
      rw [(hi t ht').self_apply_inverse, map_smul] at hh
      exact smul_right_injective _ ht.1.ne' hh
    change g.inner (e (t • θ)) (mfderiv (𝓡 n) (𝓡 n) e (t • θ) u)
      (mfderiv (𝓡 n) (𝓡 n) e (t • θ) v) = _
    rw [hderiv, hderiv, hP t ht']
  have hc0 := (g.contDiffAt_pullbackCoefficients
    (he.contMDiffAt (Metric.isOpen_ball.mem_nhds h0))).continuousAt
  have hline : Tendsto (fun t : ℝ => t • θ) (𝓝[>] 0) (𝓝 0) := by
    have hh : ContinuousAt (fun t : ℝ => t • θ) 0 := by fun_prop
    simpa only [zero_smul] using hh.continuousWithinAt (s := Ioi 0) |>.tendsto
  have hc' : ContinuousAt (fun z => g.pullbackCoefficients e z u v) 0 :=
    (hc0.clm_apply continuousAt_const).clm_apply continuousAt_const
  have hc := hc'.tendsto.comp hline
  have hlim : g.pullbackCoefficients e 0 u v = inner ℝ (A 1 u) (A 1 v) := by
    apply tendsto_nhds_unique hc
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact (hpair t ⟨ht.1,ht.2.le⟩).symm
  have hh := hpair 1 (by simp)
  rw [one_smul, ← hlim, hmetric] at hh
  exact hh

end PoincareMT.RiemannianMetric

namespace PoincareMT.RiemannianMetric

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

set_option maxHeartbeats 1000000 in
/-- The canonical complete exponential of a flat metric is smooth and
its differential at every initial vector is an isometry. -/
theorem globalExponential_of_zero_curvature
    (g : RiemannianMetric n M) (D : LeviCivitaData g) (hc : MetricComplete g)
    (hflat : ∀ x (v w y z : TangentSpace (𝓡 n) x), D.curvatureTensor x v w y z = 0)
    (p : M) (v : EuclideanSpace ℝ (Fin n)) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ (g.globalExponential hc p) v ∧
      ∀ u w : TangentSpace (𝓡 n) p,
        g.inner (g.globalExponential hc p v)
          (mfderiv (𝓡 n) (𝓡 n) (g.globalExponential hc p) v u)
          (mfderiv (𝓡 n) (𝓡 n) (g.globalExponential hc p) v w) = g.inner p u w := by
  let R := g.tangentNorm p v + 1
  have hR : 0 < R := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
  obtain ⟨L, e, hL, he, he0, hed, hgeo⟩ :=
    g.exists_orthonormal_radial_exponential_of_metricComplete hc p hR
  have hnorm : ‖L.symm v‖ = g.tangentNorm p v := by
    simpa only [L.apply_symm_apply] using
      (g.tangentNorm_orthonormal_frame p L hL (L.symm v)).symm
  have hvmem : L.symm v ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right, hnorm]
    exact lt_add_one _
  have heq : g.globalExponential hc p =ᶠ[𝓝 v] e ∘ L.symm := by
    filter_upwards [L.symm.continuous.continuousAt.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds hvmem)] with w hw
    simpa only [L.apply_symm_apply, Function.comp_apply] using
      g.globalExponential_eq_radial_exponential hc p hR L e he0 hed
        (fun z hz => (hgeo z hz).1) hw
  have hev := he.contMDiffAt (Metric.isOpen_ball.mem_nhds hvmem)
  have hLs : ContMDiffAt (𝓡 n) (𝓡 n) ∞ L.symm v :=
    contMDiffAt_iff_contDiffAt.mpr L.symm.contDiff.contDiffAt
  refine ⟨(hev.comp v hLs).congr_of_eventuallyEq heq, ?_⟩
  have hmetric := g.pullbackCoefficients_zero_of_orthonormal p
    (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))) he0 hed hL
  intro u w
  have hinner := g.pullbackCoefficients_eq_inner_of_zero_curvature D hflat hR he
    (fun z hz => (hgeo z hz).1) hmetric hvmem (L.symm u) (L.symm w)
  rw [heq.mfderiv_eq, heq.self_of_nhds, mfderiv_comp v (hev.mdifferentiableAt (by simp))
    (hLs.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, L.symm.fderiv]
  rw [← hL, g.chartCoefficients_self, L.apply_symm_apply, L.apply_symm_apply] at hinner
  exact hinner

end PoincareMT.RiemannianMetric

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  [ChartedSpace (Fin 1 → ℂ) X] [IsManifold 𝓘(ℂ, Fin 1 → ℂ) 1 X]
  {g : RiemannianMetric 2 X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {d : ℕ} {p : X}

/-- On a complex curve above the first threshold, every complete
exponential has isometric differential everywhere. -/
theorem curve_exponential_isometric_differential
    (ha : K.AtlasCompatible 1) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hpos : 1 ≤ d)
    (hsize : N₂ 1 d + 1 ≤ Module.finrank ℂ (O 1 p d))
    (q : X) (v : EuclideanSpace ℝ (Fin 2)) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ (g.globalExponential hc q) v ∧
      ∀ u w : TangentSpace (𝓡 2) q,
        g.inner (g.globalExponential hc q v)
          (mfderiv (𝓡 2) (𝓡 2) (g.globalExponential hc q) v u)
          (mfderiv (𝓡 2) (𝓡 2) (g.globalExponential hc q) v w) = g.inner q u w :=
  g.globalExponential_of_zero_curvature D hc
    (K.curve_curvature_zero ha hc hd hb hpos hsize) q v

/-- The maximal-dimension formulation for curves. -/
theorem curve_exponential_of_maximal_dimension
    (ha : K.AtlasCompatible 1) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hpos : 1 ≤ d)
    (hmax : Module.finrank ℂ (O 1 p d) = N₁ 1 d) (q : X) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (g.globalExponential hc q) ∧
      ∀ v : EuclideanSpace ℝ (Fin 2), ∀ u w : TangentSpace (𝓡 2) q,
        g.inner (g.globalExponential hc q v)
          (mfderiv (𝓡 2) (𝓡 2) (g.globalExponential hc q) v u)
          (mfderiv (𝓡 2) (𝓡 2) (g.globalExponential hc q) v w) = g.inner q u w := by
  have hsize : N₂ 1 d + 1 ≤ Module.finrank ℂ (O 1 p d) := by
    rw [hmax]
    exact second_lt_first le_rfl hpos
  have h := K.curve_exponential_isometric_differential ha hc hd hb hpos hsize q
  exact ⟨fun v => (h v).1, fun v => (h v).2⟩

end KahlerRigidity.Liu.ParallelComplexStructure
