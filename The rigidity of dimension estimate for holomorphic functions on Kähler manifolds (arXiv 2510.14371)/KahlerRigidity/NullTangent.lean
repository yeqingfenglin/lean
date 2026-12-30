/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0 as described in the file LICENSE.
The finite dimensional continuity calculation adapts
PoincareLib/Geometry/Riemannian/Soul/Point/Terminal/StrictCurvature/Uniform
and the initial velocity calculation adapts
PoincareLib/Geometry/Riemannian/Comparison/Injectivity/Radius/TotalExponential,
commit 62db01af9388dc1d9b56b66d6674f4c09b2318a2.
-/
import KahlerRigidity.ExtremalRays
import PoincareLib.Geometry.Riemannian.Comparison.Injectivity.Radius.TotalExponential

/-!
# Limiting tangent directions at sharp maximum points

Normalize initial velocities of short maximum segments in an orthonormal
frame at the pole. Compactness and the first derivative of the exponential
give a common tangent direction for all smooth coordinate functions.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter PoincareMT PoincareMT.RiemannianMetric
open scoped Manifold Topology ContDiff Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

private theorem continuousAt_multilinear_of_basis
    {X V ι κ : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis ι ℝ V)
    (A : X → MultilinearMap ℝ (fun _ : κ => V) ℝ)
    {x : X} {v : X → κ → V}
    (hA : ∀ p : κ → ι, ContinuousAt (fun y => A y (fun j => b (p j))) x)
    (hv : ContinuousAt v x) : ContinuousAt (fun y => A y (v y)) x := by
  classical
  have heq (y : X) : A y (v y) = ∑ p : κ → ι,
      (∏ j, b.repr (v y j) (p j)) * A y (fun j => b (p j)) := by
    conv_lhs => rw [show v y = (fun j => ∑ i, b.repr (v y j) i • b i) by
      funext j
      exact (b.sum_repr (v y j)).symm]
    rw [(A y).map_sum]
    simp only [MultilinearMap.map_smul_univ, smul_eq_mul]
  simp_rw [heq]
  apply tendsto_finsetSum
  intro p _
  apply ContinuousAt.mul _ (hA p)
  apply tendsto_finsetProd
  intro j _
  simp only [b.repr_apply_apply]
  exact continuousAt_const.inner ((continuous_apply j).continuousAt.comp hv)

/-- The zero set of the holomorphic curvature numerator is closed at a
fixed pole. This avoids continuity questions for the sectional quotient
at the zero vector. -/
theorem continuous_holomorphic_numerator (p : X) :
    Continuous (fun v : TangentSpace (𝓡 m) p =>
      D.curvatureTensor p (K.J p v) v (K.J p v) v) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 m) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨A, hA⟩ := D.curvatureTensor_multilinear p
  have htuple : Continuous (fun v : TangentSpace (𝓡 m) p =>
      ![K.J p v, v, K.J p v, v]) := by
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop
  apply continuous_iff_continuousAt.mpr
  intro v
  have hc := continuousAt_multilinear_of_basis (g.orthonormalBasis p)
    (fun _ : TangentSpace (𝓡 m) p => A)
    (fun _ => continuousAt_const) (htuple.continuousAt (x := v))
  simpa [← hA, LeviCivitaData.riemannEvaluation] using hc

/-- The parameter used by the canonical complete exponential agrees with
the intrinsic initial velocity of any minimizing segment. -/
private theorem exponential_initial_velocity (hc : MetricComplete g)
    {γ : ℝ → X} (hγ : g.IsGeodesicOn γ (Icc 0 1)) :
    g.globalExponential hc (γ 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 m) γ 0 1) = γ 1 := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by simp
  have hd := (hγ.hasDerivAt_chart_at h0 (γ 0) (mem_extChartAt_source _)).1
  have hchart := (contMDiffAt_extChartAt' (I := 𝓡 m) (n := ∞)
    (mem_chart_source _ (γ 0))).mdifferentiableAt (by simp)
  have hcomp := congrArg (fun L => L 1)
    (mfderiv_comp 0 hchart ((hγ.contMDiffAt h0).mdifferentiableAt (by simp)))
  rw [mfderiv_eq_fderiv, mfderiv_extChartAt_self] at hcomp
  exact g.globalExponential_eq_endpoint hc (γ 0) _ hγ rfl (hd.congr_deriv hcomp)

/-- The first jet at zero of a coordinate function in geodesic coordinates. -/
private theorem exponential_first_jet (hc : MetricComplete g) (p : X)
    {c : X → Fin n → ℂ} (hs : ContMDiffAt (𝓡 m) 𝓘(ℝ, Fin n → ℂ) ∞ c p) :
    g.globalExponential hc p 0 = p ∧
      HasFDerivAt (c ∘ g.globalExponential hc p)
        (show EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin n → ℂ) from mvfderiv (𝓡 m) c p) 0 := by
  obtain ⟨e, h0, he0, he, _, hd, heq⟩ :=
    g.exists_exponential_chart_eq_globalExponential_nhds hc p
  have hsm := (he.contMDiffAt (e.open_source.mem_nhds h0)).mdifferentiableAt (by simp)
  have hchart := (contMDiffAt_extChartAt' (I := 𝓡 m) (n := ∞)
    (mem_chart_source _ p)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp_of_eq hchart hsm he0
  rw [mfderiv_eq_fderiv, he0, mfderiv_extChartAt_self] at hcomp
  have hm : (show EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)
      from mfderiv (𝓡 m) (𝓡 m) e 0) = ContinuousLinearMap.id ℝ _ := by
    exact hcomp.symm.trans hd.fderiv
  refine ⟨heq.self_of_nhds.trans he0, ?_⟩
  have hsc := hs.mdifferentiableAt (by simp)
  have hc' := mfderiv_comp_of_eq hsc hsm he0
  rw [mfderiv_eq_fderiv, he0] at hc'
  have hec : DifferentiableAt ℝ (c ∘ e) 0 :=
    mdifferentiableAt_iff_differentiableAt.mp (hsc.comp_of_eq 0 hsm he0)
  apply HasFDerivAt.congr_of_eventuallyEq _ (heq.fun_comp c)
  convert hec.hasFDerivAt using 1
  rw [hc']
  simp only [hm]
  rfl

/-- Convergence of scaled differences allows the unit direction to vary. -/
private theorem scaled_differences {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {L : E →L[ℝ] F} (hf : HasFDerivAt f L 0)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hr0 : Tendsto r atTop (𝓝 0))
    {v : ℕ → E} {u : E} (hv : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun i => (r i)⁻¹ • (f (r i • v i) - f 0)) atTop (𝓝 (L u)) := by
  have hr' : Tendsto (fun i => r i • v i) atTop (𝓝 0) := by
    simpa only [zero_smul] using hr0.smul hv
  have hh := ((hasFDerivAt_iff_tendsto.mp hf).comp hr').mul hv.norm
  rw [zero_mul] at hh
  have hdiff : Tendsto (fun i => (r i)⁻¹ • (f (r i • v i) - f 0) - L (v i))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine hh.congr' (Eventually.of_forall ?_)
    intro i
    simp only [Function.comp_apply, sub_zero]
    by_cases hvi : v i = 0
    · simp [hvi]
    have hri := hr i
    have hnorm := norm_pos_iff.mpr hvi
    rw [show (r i)⁻¹ • (f (r i • v i) - f 0) - L (v i) =
      (r i)⁻¹ • (f (r i • v i) - f 0 - L (r i • v i)) by
        symm
        rw [smul_sub, map_smul, inv_smul_smul₀ hri.ne']]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hri.le,
      Real.norm_of_nonneg (inv_pos.mpr hri).le]
    field_simp
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hdiff.add (L.continuous.continuousAt.tendsto.comp hv)


variable [ConnectedSpace X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

set_option maxHeartbeats 1600000 in
/-- A sharp power bound has a maximum sequence approaching the pole in a
single null holomorphic direction. The chosen subsequence works
simultaneously for every smooth chart and every smooth test map. -/
theorem null_tangent_of_power_bound_of_sectional
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hsec : ∀ x (u : TangentSpace (𝓡 m) x), u ≠ 0 → 0 ≤ D.sectionalCurvature x u (K.J x u))
    {p : X} {f : X → ℂ} {d : ℕ} {C : ℝ}
    (hf : f ∈ holomorphicAlgebra n) (hpos : 1 ≤ d) (hC : 0 < C)
    (hbound : ∀ x, ‖f x‖ ≤ C * dist p x ^ d)
    (hsphere : ∀ r : ℝ, 0 < r → ∃ x, dist p x = r ∧ ‖f x‖ = C * r ^ d) :
    ∃ (u : TangentSpace (𝓡 m) p) (x : ℕ → X) (r : ℕ → ℝ),
      u ≠ 0 ∧ g.inner p u u = 1 ∧ D.sectionalCurvature p u (K.J p u) = 0 ∧
      Tendsto x atTop (𝓝 p) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ i, 0 < r i ∧ dist p (x i) = r i ∧ ‖f (x i)‖ = C * r i ^ d) ∧
      ∀ c : X → Fin n → ℂ, ContMDiffAt (𝓡 m) 𝓘(ℝ, Fin n → ℂ) ∞ c p →
        Tendsto (fun i => (r i : ℂ)⁻¹ • (c (x i) - c p)) atTop
          (𝓝 (mvfderiv (𝓡 m) c p u)) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 m) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (TangentSpace (𝓡 m) p) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓡 m) : X → Type _) p
  obtain ⟨R,hR,hseg⟩ := K.vanishing_segments_near_pole hc hd
    (K.radialParallelNonneg_iff.mpr hsec) p
  obtain ⟨hs,hl⟩ := K.smooth_and_linear ha hf
  let r : ℕ → ℝ := fun i => R / 2 * (1 / (i + 1 : ℝ))
  have hr (i : ℕ) : 0 < r i := by unfold r; positivity
  have hrR (i : ℕ) : r i < R := by
    have h : 1 / (i + 1 : ℝ) ≤ 1 := by
      apply (div_le_one (by positivity : 0 < (i + 1 : ℝ))).mpr
      simp
    exact (mul_le_of_le_one_right (half_pos hR).le h).trans_lt (half_lt_self hR)
  have hr0 : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := R / 2)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hex (i : ℕ) : ∃ (x : X) (v : TangentSpace (𝓡 m) p),
      dist p x = r i ∧ ‖f x‖ = C * r i ^ d ∧ ‖v‖ = r i ∧
      g.globalExponential hc p v = x ∧ D.curvatureTensor p (K.J p v) v (K.J p v) v = 0 := by
    obtain ⟨x,hx,hfx⟩ := hsphere _ (hr i)
    have hpx : 0 < dist p x := hx.symm ▸ hr i
    obtain ⟨γ,hγ₀,hγ₁,⟨I,_,hsub,hgeo⟩,hcurv⟩ :=
      hseg f d C x hs hl hpos hC hpx (hx.trans_lt (hrR i)) hbound (by rw [hx]; exact hfx)
    obtain ⟨hspd,hsec⟩ := hcurv 0 (by simp)
    let w := mfderiv 𝓘(ℝ, ℝ) (𝓡 m) γ 0 1
    have hev : g.globalExponential hc (γ 0) w = x :=
      (exponential_initial_velocity hc (γ := γ) (fun t ht => hgeo t (hsub ht))).trans hγ₁
    have h : ∃ v : TangentSpace (𝓡 m) (γ 0),
        g.tangentNorm (γ 0) v = r i ∧ g.globalExponential hc (γ 0) v = x ∧
        D.sectionalCurvature (γ 0) v (K.J (γ 0) v) = 0 :=
      ⟨w,hspd.trans hx,hev,hsec⟩
    rw [hγ₀] at h
    obtain ⟨v, hv, hev, hz⟩ := h
    have hvn : ‖v‖ = r i := by
      change Real.sqrt (inner ℝ v v) = r i at hv
      rwa [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] at hv
    have hne : v ≠ 0 := norm_pos_iff.mp ((hr i).trans_eq hvn.symm)
    rw [K.sectional_J] at hz
    exact ⟨x,v,hx,hfx,hvn,hev,
      (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero 2 (g.pos p v hne).ne')⟩
  choose x v hx hfx hv hev hzero using hex
  let a := fun i => (r i)⁻¹ • v i
  have ha' (i : ℕ) : a i ∈ Metric.sphere (0 : TangentSpace (𝓡 m) p) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    unfold a
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hr i)).le, hv, inv_mul_cancel₀ (hr i).ne']
  obtain ⟨u,hu,φ,hφ,ht⟩ := (isCompact_sphere _ _).tendsto_subseq ha'
  rw [Metric.mem_sphere, dist_zero_right] at hu
  have hu0 : u ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq hu.symm)
  have hn : D.curvatureTensor p (K.J p u) u (K.J p u) u = 0 := by
    have hlim := ((K.continuous_holomorphic_numerator p).tendsto u).comp ht
    apply tendsto_nhds_unique hlim
    apply tendsto_const_nhds.congr'
    filter_upwards with i
    simp only [Function.comp_apply, a, map_smul, D.curvatureTensor_smul_first,
      D.curvatureTensor_smul_second, D.curvatureTensor_smul_third, D.curvatureTensor_smul_last,
      hzero, mul_zero]
  have hsec : D.sectionalCurvature p u (K.J p u) = 0 := by
    rw [K.sectional_J]
    change D.curvatureTensor p (K.J p u) u (K.J p u) u / _ = 0
    rw [hn,zero_div]
  have hx0 : Tendsto x atTop (𝓝 p) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hr0.eventually (gt_mem_nhds hε)] with i hi
    rw [dist_comm,hx]
    exact hi
  have hunit : g.inner p u u = 1 := by
    change inner ℝ u u = 1
    rw [real_inner_self_eq_norm_sq,hu,one_pow]
  refine ⟨u,x ∘ φ,r ∘ φ,hu0,hunit,hsec,hx0.comp hφ.tendsto_atTop,hr0.comp hφ.tendsto_atTop,
    fun i => ⟨hr _,hx _,hfx _⟩,?_⟩
  intro c hc'
  obtain ⟨hbase, hj⟩ := exponential_first_jet hc p hc'
  have htv : Tendsto (show ℕ → EuclideanSpace ℝ (Fin m) from a ∘ φ) atTop
      (𝓝 (show EuclideanSpace ℝ (Fin m) from u)) := ht
  have hlim := scaled_differences hj (fun i => hr (φ i)) (hr0.comp hφ.tendsto_atTop) htv
  apply hlim.congr'
  filter_upwards with i
  simp only [Function.comp_apply, a, smul_inv_smul₀ (hr _).ne', hev, hbase,
    ← Complex.ofReal_inv, Complex.coe_smul]

/-- The bisectional specialization used for the first rigidity threshold. -/
theorem null_tangent_of_power_bound
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    {p : X} {f : X → ℂ} {d : ℕ} {C : ℝ}
    (hf : f ∈ holomorphicAlgebra n) (hpos : 1 ≤ d) (hC : 0 < C)
    (hbound : ∀ x, ‖f x‖ ≤ C * dist p x ^ d)
    (hsphere : ∀ r : ℝ, 0 < r → ∃ x, dist p x = r ∧ ‖f x‖ = C * r ^ d) :
    ∃ (u : TangentSpace (𝓡 m) p) (x : ℕ → X) (r : ℕ → ℝ),
      u ≠ 0 ∧ g.inner p u u = 1 ∧ D.sectionalCurvature p u (K.J p u) = 0 ∧
      Tendsto x atTop (𝓝 p) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ i, 0 < r i ∧ dist p (x i) = r i ∧ ‖f (x i)‖ = C * r i ^ d) ∧
      ∀ c : X → Fin n → ℂ, ContMDiffAt (𝓡 m) 𝓘(ℝ, Fin n → ℂ) ∞ c p →
        Tendsto (fun i => (r i : ℂ)⁻¹ • (c (x i) - c p)) atTop
          (𝓝 (mvfderiv (𝓡 m) c p u)) :=
  K.null_tangent_of_power_bound_of_sectional ha hc hd (fun x u _ => K.sectional_nonneg hb x u)
    hf hpos hC hbound hsphere

end KahlerRigidity.Liu.ParallelComplexStructure
